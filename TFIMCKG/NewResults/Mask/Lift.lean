module

public import TFIMCKG.NewResults.Mask.Double
import TFIMCKG.NewResults.Mask.Signed
import TFIMCKG.ExteriorWeylBasis

/-!
# A signed lift from the disagreement of two replicas

Appendix I.3.3, p. 111, L4621–4623. For a fixed disagreement pattern,
ordinary edges retain twice their coupling on equal colors. Crossed
edges retain twice its magnitude on opposite colors. In the lift the
sign of each surviving crossed edge depends on its destination color.
-/

public noncomputable section
namespace TFIMCKG

variable {V E : Type} (s d : E → V)

/-- Swap destinations on the chosen edges and reverse the spin only
on the crossing from the second sheet to the first. -/
@[expose] def signedLiftWeight [Fintype E] (J : E → ℝ) (p : E → Bool) (x y : SpinConfig V) :=
  Real.exp (∑ e, (J e * spin (x (s e)) * spin (if p e then y (d e) else x (d e)) +
    J e * spin (y (s e)) * spin (if p e then !(x (d e)) else y (d e))))

private def liftBonds (J : E → ℝ) (p : E → Bool) (c : SpinConfig V) (e : E) :=
  if c (s e) = (c (d e) ^^ p e) then 2 * J e else 0

variable [Fintype V] [Fintype E]

private theorem signedLiftWeight_xor (J : E → ℝ) (p : E → Bool) (c x : SpinConfig V) :
    let y := exteriorSpinXor c x
    let P := liftBonds s d J p c
    let q := fun e => p e && c (d e)
    signedLiftWeight s d J p x y = disorderedIsingWeight s d (sheetSign q * P) 0 x ∧
    disorderedIsingWeight s d J 0 x * disorderedIsingWeight s d (sheetSign p * J) 0 y =
      disorderedIsingWeight s d P 0 x := by
  intro y P q
  simp only [signedLiftWeight, disorderedIsingWeight, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, Real.exp_zero, mul_one, fkSpinWeight, ← Real.exp_sum,
    ← Real.exp_add, ← Finset.sum_add_distrib]
  constructor <;> refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  all_goals
    cases he : p e <;> cases hi : c (s e) <;> cases hj : c (d e) <;>
      simp [y, P, q, exteriorSpinXor, liftBonds, sheetSign, he, hi, hj, spin_not] <;> ring

variable [DecidableEq V] {J : E → ℝ}

private theorem sum_signedLiftWeight_xor_le (hJ : 0 ≤ J) (p : E → Bool) (c : SpinConfig V) :
    (∑ x, signedLiftWeight s d J p x (exteriorSpinXor c x)) ≤
    ∑ x, disorderedIsingWeight s d J 0 x *
      disorderedIsingWeight s d (sheetSign p * J) 0 (exteriorSpinXor c x) := by
  have hp : 0 ≤ liftBonds s d J p c := by
    intro e
    exact ite_nonneg (mul_nonneg (by norm_num) (hJ e)) le_rfl
  have h := fieldLogZ_signed_le s d hp
    (fun e => (abs_sheetSign (fun i => p i && c (d i)) e).le)
  rw [fieldLogZ, fieldLogZ,
    Real.log_le_log_iff (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _))
      (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _))] at h
  simp_rw [(signedLiftWeight_xor s d J p c _).1, (signedLiftWeight_xor s d J p c _).2]
  exact h

/-- The signed two-sheet partition is bounded by the product of the
ordinary base partition and the base partition twisted along the seam. -/
theorem log_sum_signedLiftWeight_le (hJ : 0 ≤ J) (p : E → Bool) :
    Real.log (∑ x, ∑ y, signedLiftWeight s d J p x y) ≤
      fieldLogZ s d (sheetSign p * J) 0 + fieldLogZ s d J 0 := by
  have reindex (F : SpinConfig V → SpinConfig V → ℝ) :
      (∑ x, ∑ y, F x y) = ∑ c, ∑ x, F x (exteriorSpinXor c x) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hi : Function.Involutive (fun c => exteriorSpinXor c x) :=
      fun c => ((exterior_spin_xor_relation _ c x).mpr rfl).symm
    exact Equiv.sum_comp (hi.toPerm _) (F x)
  rw [add_comm, fieldLogZ, fieldLogZ,
    ← Real.log_mul (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne'
      (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne']
  refine Real.log_le_log
    (Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty) Finset.univ_nonempty) ?_
  rw [Finset.sum_mul_sum, reindex (signedLiftWeight s d J p),
    reindex (fun x y => disorderedIsingWeight s d J 0 x *
      disorderedIsingWeight s d (sheetSign p * J) 0 y)]
  exact Finset.sum_le_sum fun c _ => sum_signedLiftWeight_xor_le s d hJ p c

end TFIMCKG
