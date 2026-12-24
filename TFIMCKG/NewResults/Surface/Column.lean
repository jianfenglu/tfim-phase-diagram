module

public import TFIMCKG.NewResults.Transfer.Torus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Free-height cylinders as finite positive moments

Appendix J.4.1 and J.4.3, pp. 127–128, L5083–5094 and L5116–5119.
In the open direction there are exactly `n` steps for `n+1` rows. The
time action is part of the row energy in the counting-measure convention.
Both endpoint vectors therefore include half of that action.
-/

public noncomputable section
namespace TFIMCKG

open Matrix

/-- Rotate an open cylinder and sum over whole rows. The transverse seam
stays in the row energy, with no restriction on the circumference. -/
theorem cylinderLogZ_eq_log_openPartition (K g X : ℝ) (M W n : ℕ) :
    cylinderLogZ K g X 0 M W (n+1) =
      Real.log (openPartition (columnEnergy (h := W) (M := M) K g X) (columnPair K) 0 0 n) := by
  let e := Equiv.curry (CylinderVertex (n+1) W) (Fin (M+1)) Bool
  let f := Equiv.curry (Fin (n+1)) (Fin W) (SlabTrace M)
  rw [cylinderLogZ_swap, cylinderLogZ, fieldLogZ, openPartition]
  refine congrArg Real.log (Fintype.sum_equiv (e.trans f) _ _ fun z => ?_)
  have h := cylinderAction_exp K g 0 X (e z)
  rw [cylinderAction_open] at h
  simp only [openEnergy, Pi.zero_apply, add_zero, disorderedIsingWeight, zero_mul,
    Finset.sum_const_zero, Real.exp_zero, mul_one]
  exact h.symm

/-- The open orientation in (J.17), including a single row at `n = 0`. -/
theorem exp_cylinderLogZ_eq_openEnd (K g X : ℝ) (M W n : ℕ) :
    Real.exp (cylinderLogZ K g X 0 M W (n+1)) =
      let v := openEnd (columnEnergy (h := W) (M := M) K g X) 0
      v ⬝ᵥ (cylinderTransfer K g X W M ^ n) *ᵥ v := by
  rw [cylinderLogZ_eq_log_openPartition, Real.exp_log (openPartition_pos _ _ _ _ _),
    openPartition_eq]
  rfl

private theorem exists_dotProduct_pow_moments {X : Type} [Fintype X] [DecidableEq X]
    {T : Matrix X X ℝ} (hT : T.PosSemidef) (v : X → ℝ) :
    ∃ μ x : X → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ x i) ∧
      ∀ n : ℕ, v ⬝ᵥ (T ^ n) *ᵥ v = ∑ i, μ i * x i ^ n := by
  let H := hT.isHermitian
  let U : Matrix X X ℝ := H.eigenvectorUnitary
  refine ⟨fun i => (Uᵀ *ᵥ v) i ^ 2, H.eigenvalues, fun _ => sq_nonneg _,
    hT.eigenvalues_nonneg, fun n => ?_⟩
  conv_lhs =>
    rw [H.spectral_theorem, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
  change v ⬝ᵥ (U * diagonal (H.eigenvalues ^ n) * star U) *ᵥ v = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.pow_apply, mul_comm (H.eigenvalues i ^ n), ← mul_assoc, ← sq]

/-- A single positive spectral measure realizes all the mesh partition
functions at heights `(j+1)*d`. The weight absorbs the first `d-1` steps. -/
theorem cylinderLogZ_free_moments {K : ℝ} (hK : 0 ≤ K) (g : ℝ) (M W : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ μ x : RodColumn W M → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ x i) ∧
      ∀ j : ℕ, Real.exp (cylinderLogZ K g K 0 M W ((j+1)*d)) = ∑ i, μ i * x i ^ j := by
  let E := columnEnergy (h := W) (M := M) K g K
  obtain ⟨μ, x, hμ, hx, hm⟩ :=
    exists_dotProduct_pow_moments (openKernel_posSemidef_columnPair hK E) (openEnd E 0)
  refine ⟨fun i => μ i * x i ^ (d-1), fun i => x i ^ d,
    fun i => mul_nonneg (hμ i) (pow_nonneg (hx i) _), fun i => pow_nonneg (hx i) _,
    fun j => ?_⟩
  have he : (j+1)*d = (d-1 + d*j) + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j d]
    omega
  rw [he, exp_cylinderLogZ_eq_openEnd]
  refine (hm _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [pow_add, pow_mul, mul_assoc]

end TFIMCKG
