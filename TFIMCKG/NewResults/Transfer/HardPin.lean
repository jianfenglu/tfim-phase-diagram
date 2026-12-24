module

public import TFIMCKG.NewResults.Transfer.Growth
public import TFIMCKG.NewResults.Transfer.Pin

/-!
# Monotonicity of the finite hard pin

K.3.2, p. 149, L5607. Write the paths in the two halves outwards from
the central column x. Each half contributes half its action. The ratio
is the probability of the constant-plus central column in a strip
extending N columns to the left and n to the right, free at both ends.
-/

public section
namespace TFIMCKG
open Matrix

theorem columnPinProb_monotone {K g : ℝ} {h : ℕ} (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h) (M N : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    let p := fixedColumn h M true
    let G := fun (k : ℕ) (x : RodColumn h M) =>
      ∑ z : Fin k → RodColumn h M, Real.exp
        (openEnergy E (columnPair K) 0 0 (Fin.cons x z : Fin (k+1) → RodColumn h M) - E x / 2)
    Monotone (fun n : ℕ => (G N p * G n p) / (∑ x, G N x * G n x)) := by
  intro E p G
  let T := cylinderTransfer K g K h M
  let v := openEnd E 0
  let F := fun k : ℕ => (T ^ k) *ᵥ v
  have hG (k : ℕ) (x : RodColumn h M) : G k x = F k x := by
    cases k with
    | zero =>
      simp [G, F, v, openEnd, openEnergy, Fintype.sum_unique]
      ring_nf
    | succ m =>
      rw [show F (m+1) x = _ from (openPartition_left E (columnPair K) 0 x m).symm,
        openPartition, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [openEnergy_cons E (columnPair K) 0 0 m x z, ← Real.exp_add, Pi.zero_apply]
      exact congrArg Real.exp (by ring)
  simp only [hG]
  have hp (k : ℕ) (x : RodColumn h M) : 0 < F k x := by
    cases k with
    | zero =>
      rw [show F 0 x = v x by simp [F]]
      exact Real.exp_pos _
    | succ m =>
      rw [show F (m+1) x = _ from (openPartition_left E (columnPair K) 0 x m).symm]
      exact mul_pos (Real.exp_pos _) (openPartition_pos _ _ _ _ _)
  have hZ (k : ℕ) : 0 < ∑ x, F N x * F k x :=
    Finset.sum_pos (fun x _ => mul_pos (hp N x) (hp k x)) Finset.univ_nonempty
  refine monotone_nat_of_le_succ fun n => ?_
  rw [div_le_div_iff₀ (hZ n) (hZ (n+1)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h : F (n+1) x * F n p ≤ F n x * F (n+1) p := column_growth_allPlus hK hg hh x n
  calc
    _ = F N p * F N x * (F (n+1) x * F n p) := by ring
    _ ≤ F N p * F N x * (F n x * F (n+1) p) :=
      mul_le_mul_of_nonneg_left h (mul_pos (hp N p) (hp N x)).le
    _ = _ := by ring

end TFIMCKG
