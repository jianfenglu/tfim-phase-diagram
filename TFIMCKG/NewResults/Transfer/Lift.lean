module

public import TFIMCKG.NewResults.Transfer.Torus
public import TFIMCKG.NewResults.Mask.Lift
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The signed lift of a spatial seam

Appendix I.3.3, p. 111, L4621–4623. Take the height direction for the
doubled axis. Each step advances both replicas. At the last step their
destinations are exchanged, and only the second target is reversed.
This inserts exactly one spin reversal around the doubled period.
-/

public noncomputable section
namespace TFIMCKG

variable {h w M : ℕ}

section Paths

open scoped Kronecker

variable {X : Type} (E : X → ℝ) (J : X → X → ℝ) (F : X → X)

private def pairedEnergy (x : X × X) := E x.1 + E x.2

private def pairedInteraction (x y : X × X) := J x.1 y.1 + J x.2 y.2

private def liftSwap (x : X × X) := (x.2, F x.1)

private def liftRowWeight (z : Fin h → X × X) :=
  Real.exp ((∑ i, pairedEnergy E (z i)) +
    ∑ i, pairedInteraction J (z i)
      (if i.val + 1 = h then liftSwap F (z (finRotate h i)) else z (finRotate h i)))

variable [Fintype X] [DecidableEq X]

private theorem pow_paired_openKernel (n : ℕ) :
    openKernel (pairedEnergy E) (pairedInteraction J) ^ n =
      (openKernel E J ^ n) ⊗ₖ (openKernel E J ^ n) := by
  have hp : openKernel (pairedEnergy E) (pairedInteraction J) =
      openKernel E J ⊗ₖ openKernel E J := by
    ext ⟨x,y⟩ ⟨u,v⟩
    rw [Matrix.kronecker_apply]
    simp only [openKernel, Matrix.of_apply, pairedEnergy, pairedInteraction, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  induction n with
  | zero => simp only [pow_zero, Matrix.one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, hp, ← Matrix.mul_kronecker_mul, pow_succ]

private theorem sum_liftRowWeight (hF : ∀ x, E (F x) = E x) (hh : 1 ≤ h) :
    (∑ z : Fin h → X × X, liftRowWeight E J F z) =
      ∑ x, (openKernel E J ^ (h+h)) x (F x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hs (x : X × X) : pairedEnergy E (liftSwap F x) = pairedEnergy E x := by
    simp only [pairedEnergy, liftSwap, hF, add_comm]
  unfold liftRowWeight
  rw [sum_exp_eq_sum_openKernel_pow _ _ n _ hs, pow_paired_openKernel, Fintype.sum_prod_type,
    pow_add _ (n+1) (n+1)]
  simp only [liftSwap, Matrix.kronecker_apply, Matrix.mul_apply]

end Paths

/-- Unpack both rows of trajectories at each height as a pair of spin configurations. -/
private def pairedRows (w h M : ℕ) :
    (Fin h → RodColumn w M × RodColumn w M) ≃
      SpinConfig (GraphFKVertex (CylinderVertex w h) M) ×
        SpinConfig (GraphFKVertex (CylinderVertex w h) M) where
  toFun z := (fun v => (z v.1.2).1 v.1.1 v.2, fun v => (z v.1.2).2 v.1.1 v.2)
  invFun a j := (fun i t => a.1 ((i,j),t), fun i t => a.2 ((i,j),t))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem signedLiftWeight_rows (K g : ℝ) (z : Fin h → RodColumn w M × RodColumn w M) :
    signedLiftWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (transverseSwap w h M)
      (pairedRows w h M z).1 (pairedRows w h M z).2 =
    liftRowWeight (columnEnergy K g K) (columnPair K) (reverseColumn w M) z := by
  let b (j : Fin h) := if j.val + 1 = h then
    liftSwap (reverseColumn w M) (z (finRotate h j)) else z (finRotate h j)
  have hx (i : Fin w) (j : Fin h) (t : Fin (M+1)) :
      (if j.val + 1 = h then (z (finRotate h j)).2 i t else (z (finRotate h j)).1 i t) =
        (b j).1 i t := by
    unfold b
    split <;> rfl
  have hy (i : Fin w) (j : Fin h) (t : Fin (M+1)) :
      (if j.val + 1 = h then !((z (finRotate h j)).1 i t) else (z (finRotate h j)).2 i t) =
        (b j).2 i t := by
    unfold b
    split <;> rfl
  rw [signedLiftWeight, liftRowWeight]
  refine congrArg Real.exp ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type (α₁ := CylinderVertex w h)]
  have swap (F : Fin w → Fin h → ℝ) : (∑ i, ∑ j, F i j) = ∑ j, ∑ i, F i j := Finset.sum_comm
  simp only [Fintype.sum_prod_type (α₁ := Fin w) (α₂ := Fin h), graphFKSrc, graphFKDst,
    graphFKCoupling, cylinderSrc, cylinderDst, cylinderCoupling, Sum.elim_inl, Sum.elim_inr,
    id_eq, axialCoupling, ite_self, transverseSwap, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, pairedRows, Equiv.coe_fn_mk, hx, hy, pairedEnergy, pairedInteraction,
    columnEnergy, columnPair, traceProduct, rodTimeAction, Finset.sum_add_distrib, swap]
  ring

/-- The single signed seam around a doubled height is the sign on one
of the two crossings of the base seam. -/
theorem cylinderLogZ_eq_log_sum_signedLiftWeight (K g : ℝ) (M w : ℕ) (hh : 1 ≤ h) :
    cylinderLogZ K g K (-K) M w (h+h) =
    Real.log (∑ x, ∑ y, signedLiftWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (transverseSwap w h M) x y) := by
  rw [cylinderLogZ_swap, cylinderLogZ_eq_log_reverse (by omega : 1 ≤ h+h), cylinderTransfer,
    ← sum_liftRowWeight _ _ _ (columnEnergy_reverse K g K) hh, ← Fintype.sum_prod_type']
  exact congrArg Real.log (Fintype.sum_equiv (pairedRows w h M) _ _ fun z =>
    (signedLiftWeight_rows K g z).symm)

/-- The signed partition at doubled height is at most the product of
the signed and ordinary partitions on the base torus. -/
theorem cylinderLogZ_signed_lift {K g : ℝ} {h : ℕ}
    (hK : 0 ≤ K) (hg : 0 < g) (M w : ℕ) (hh : 1 ≤ h) :
    cylinderLogZ K g K (-K) M w (h+h) ≤
      cylinderLogZ K g K (-K) M w h + cylinderLogZ K g K K M w h := by
  have hJ : 0 ≤ graphFKCoupling (V := CylinderVertex w h) M
      (cylinderCoupling (w := w) (h := h) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have hb := log_sum_signedLiftWeight_le (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ (transverseSwap w h M)
  rw [transverseSwap_coupling] at hb
  rw [cylinderLogZ_eq_log_sum_signedLiftWeight K g M w hh]
  exact hb

end TFIMCKG
