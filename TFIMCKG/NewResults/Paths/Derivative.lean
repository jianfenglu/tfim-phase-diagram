module

public import TFIMCKG.NewResults.Paths.Mask
public import TFIMCKG.NewResults.Paths.Slice
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TFIMCKG.NewResults.ShortRoot.Local
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The derivative at zero of a mesh step resolved by the changes in `B`.
Removing the full Hamiltonian cancels the diagonal and all flips outside `B`.
This localizes the short-time norm bound in Appendix L.3.1, L5901. -/

public noncomputable section

namespace TFIMCKG

open NormedSpace
open scoped Matrix.Norms.L2Operator

section Masks

variable {ι : Type*} [Fintype ι] (B : Finset ι) (a : SpinConfig B)

/-- No spin change is observed on the diagonal. -/
theorem meshMask_diagonal (d : SpinConfig ι → ℂ) :
    meshMask B a (Matrix.diagonal d) =
      if (fun _ => false) = a then Matrix.diagonal d else 0 := by
  ext y x
  by_cases h : y = x
  · subst y
    have hxx : meshDiff B x x = fun _ => false := funext fun _ => Bool.xor_self _
    split <;> simp [*]
  · split <;> simp [h]

theorem meshMask_one :
    meshMask B a 1 = if (fun _ => false) = a then 1 else 0 := by
  simpa only [Matrix.diagonal_one] using meshMask_diagonal B a (fun _ => 1)

variable [DecidableEq ι]

/-- The restriction to `B` of the change at one site, possibly outside `B`. -/
private def meshFlipCode (i : ι) : SpinConfig B := fun j => decide (j.val = i)

private theorem meshMask_pauliX (g : ℝ) (i : ι) :
    meshMaskCLM B a ((g : ℂ) • pauliX i) =
      if meshFlipCode B i = a then (g : ℂ) • pauliX i else 0 := by
  have hflip (x : SpinConfig ι) : meshDiff B (flip i x) x = meshFlipCode B i := by
    funext j
    by_cases hj : j.val = i
    · simp only [meshDiff, meshFlipCode, hj, flip_apply_same, decide_true]
      cases x i <;> rfl
    · simp [meshDiff, meshFlipCode, flip_apply_ne hj, hj]
  ext y x
  by_cases h : y = flip i x
  · subst y
    split <;> simp [*]
  · split <;> simp [pauliX, h]

omit [Fintype ι] in
private theorem meshFlipCode_of_notMem {i : ι} (hi : i ∉ B) :
    meshFlipCode B i = fun _ => false := by
  funext j
  have hj : j.val ≠ i := fun e => hi (e ▸ j.property)
  simp [meshFlipCode, hj]

end Masks

variable {L : ℕ}

/-- The unmarked mesh step is tangent to the exact Gibbs flow at zero. -/
theorem hasDerivAt_meshSlice_zero (L : ℕ) (b : Boundary) (K g : ℝ) :
    HasDerivAt (meshSlice L b K g) (-hamiltonian L b K g) 0 := by
  rw [← meshSlice_generators_eq_neg_hamiltonian]
  unfold meshSlice
  simpa only [zero_smul, exp_zero, one_mul, mul_one, Pi.mul_def] using
    (hasDerivAt_exp_smul_const ((g : ℂ) • ∑ x : Site L, pauliX x) (0 : ℝ)).mul
      (hasDerivAt_exp_smul_const
        (Matrix.diagonal (fun r : SpinConfig (Site L) => ((K * bondSum b r : ℝ) : ℂ))) (0 : ℝ))

/-- Each observed flip transfers its first-order term from the unchanged
record to the record marking that flip. -/
private def meshSliceTangent (B : Finset (Site L)) (g : ℝ) (a : SpinConfig B) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  ∑ i ∈ B, ((if meshFlipCode B i = a then (g : ℂ) • pauliX i else 0) -
    (if (fun _ => false) = a then (g : ℂ) • pauliX i else 0))

private theorem meshSliceTangent_eq (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (a : SpinConfig B) :
    meshSliceTangent B g a = meshMaskCLM B a (-hamiltonian L b K g) +
      meshMask B a 1 * hamiltonian L b K g := by
  let D := Matrix.diagonal (fun r : SpinConfig (Site L) => ((K * bondSum b r : ℝ) : ℂ))
  let X := fun i : Site L => (g : ℂ) • pauliX i
  have hQ : -hamiltonian L b K g = (∑ i, X i) + D := by
    simpa only [Finset.smul_sum] using (meshSlice_generators_eq_neg_hamiltonian L b K g).symm
  have hD : meshMaskCLM B a D = if (fun _ => false) = a then D else 0 :=
    meshMask_diagonal B a _
  calc
    _ = ∑ i : Site L, ((if meshFlipCode B i = a then X i else 0) -
            (if (fun _ => false) = a then X i else 0)) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [meshFlipCode_of_notMem B hi, sub_self]
    _ = meshMaskCLM B a (-hamiltonian L b K g) - meshMask B a 1 * (-hamiltonian L b K g) := by
      rw [hQ, map_add, map_sum, hD, meshMask_one, Finset.sum_sub_distrib,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp only [X, meshMask_pauliX]
      split <;> simp
    _ = _ := by rw [mul_neg, sub_neg_eq_add]

private theorem hasDerivAt_meshMask_slice (B : Finset (Site L)) (b : Boundary) (K g : ℝ)
    (a : SpinConfig B) :
    HasDerivAt (fun h : ℝ => meshMask B a (meshSlice L b K g h) *
      exp (h • hamiltonian L b K g)) (meshSliceTangent B g a) 0 := by
  have h := (meshMaskCLM B a).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_meshSlice_zero L b K g)
  rw [meshSliceTangent_eq B b K g]
  simpa only [Function.comp_def, Pi.mul_def, meshSlice_zero, zero_smul, exp_zero, mul_one,
    one_mul, meshMaskCLM_apply] using h.mul (hasDerivAt_exp_smul_const (hamiltonian L b K g) (0 : ℝ))

private theorem meshSlice_pair_norm_le {α n : Type*} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]
    (u v : α) (P X R : Matrix n n ℂ) :
    (∑ a : α, ‖P * ((if u = a then X else 0) - (if v = a then X else 0)) * R‖) ≤
      2 * ‖P * X * R‖ := by
  simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  refine (Finset.sum_le_sum fun a _ => norm_sub_le _ _).trans ?_
  simp only [Finset.sum_add_distrib, apply_ite norm, norm_zero, Fintype.sum_ite_eq, two_mul]
  exact le_rfl

private theorem meshSlice_flip_shift_le (b : Boundary) {K g t : ℝ}
    (hsmall : 10 * max |K| |g| * |t| ≤ 1 / 2) (i : Site L) :
    ‖exp (t • hamiltonian L b K g) * ((g : ℂ) • pauliX i) *
      exp ((-t) • hamiltonian L b K g)‖ ≤ |g| * 2 := by
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.coe_smul t, ← Complex.coe_smul (-t), ← gaussianModularAt, ← shortRoot_shift_eq]
  exact mul_le_mul_of_nonneg_left (shortRoot_pauli_shift_le b hsmall (i, 0)) (abs_nonneg g)

private theorem meshSliceTangent_shift_le (B : Finset (Site L)) (b : Boundary) {K g t : ℝ}
    (hsmall : 10 * max |K| |g| * |t| ≤ 1 / 2) :
    (∑ a, ‖exp (t • hamiltonian L b K g) * meshSliceTangent B g a *
      exp ((-t) • hamiltonian L b K g)‖) ≤ 4 * |g| * B.card := by
  simp only [meshSliceTangent, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_le_sum fun a _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => (meshSlice_pair_norm_le _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (meshSlice_flip_shift_le b hsmall i) (by norm_num))).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Local estimate for the interaction-picture derivative of the marked mesh step.
The bound is independent of the ambient volume and holds for either boundary. -/
theorem meshSlice_exists_deriv (B : Finset (Site L)) (b : Boundary) {K g s : ℝ}
    (hs : 0 ≤ s) (hsmall : 10 * max |K| |g| * |s| ≤ 1 / 2) :
    let Q := hamiltonian L b K g
    let F := fun (h : ℝ) a => meshMask B a (meshSlice L b K g h)
    ∃ A : SpinConfig B → Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      (∑ a, ‖F 0 a‖) ≤ 1 ∧
      (∀ a, Commute Q (F 0 a)) ∧
      (∀ a, HasDerivAt (fun h => F h a * exp (h • Q)) (A a) 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) s, (∑ a, ‖exp (t • Q) * A a * exp ((-t) • Q)‖) ≤
        4 * |g| * B.card := by
  dsimp only
  refine ⟨meshSliceTangent B g, ?_, ?_, hasDerivAt_meshMask_slice B b K g, ?_⟩
  · simp [meshMask_one, apply_ite norm]
  · intro a
    rw [meshSlice_zero, meshMask_one]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  · intro t ht
    apply meshSliceTangent_shift_le
    rw [abs_of_nonneg ht.1]
    rw [abs_of_nonneg hs] at hsmall
    exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hsmall

end TFIMCKG
