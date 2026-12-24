module

public import TFIMCKG.NewResults.Transfer.Pin
public import TFIMCKG.DisorderedIsingBoundaryResponse
import TFIMCKG.CriticalMarkedPaths

/-!
# Two marked columns of a periodic slab

Appendix I.4–5, L4647–4706. Cutting the spatial circle at the two
observations gives one transfer path of length `r` and a return path
of length `3*r`. Both observations use the original time slice zero.
-/

public noncomputable section
namespace TFIMCKG

/-- Rotate the first observation to zero before splitting the cycle
at the second observation. -/
private theorem markedCycle {X : Type*} [Fintype X] [DecidableEq X]
    (T : Matrix X X ℝ) (f g : X → ℝ) {w r : ℕ} (x y : Fin w)
    (he : x.val + r = y.val) :
    (∑ z : Fin w → X, f (z x) * g (z y) * ∏ i, T (z i) (z (finRotate w i))) =
      ∑ a, ∑ b, f a * g b * ((T ^ r) a b * (T ^ (w-r)) b a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  let k : Fin (n+1) := ⟨r, by omega⟩
  let e := Equiv.addLeft x
  have hk : x + k = y := by
    apply Fin.ext
    rw [Fin.val_add]
    change (x.val + r) % (n+1) = y.val
    rw [he, Nat.mod_eq_of_lt y.isLt]
  refine Eq.trans ?_ (Eq.trans (matrixCyclic_marked_trace T f g n k).symm ?_)
  · refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl X)) _ _ fun z => ?_
    change _ = f (z (x + 0)) * g (z (x + k)) * ∏ i, T (z (x + i)) (z (x + (i + 1)))
    rw [add_zero, hk]
    congr 1
    refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
    change T (z (x + i)) (z (x + (i + 1))) = T (z (x + i)) (z (finRotate (n+1) (x + i)))
    rw [finRotate_apply, add_assoc]
  · rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_diagonal]
    dsimp only [k]
    ring

variable {w h M : ℕ}

/-- Group the mesh spins into columns. The two half-energies per column
recombine because the axial successor permutes the columns. -/
private theorem cylinderWeight_product (K g : ℝ) (z : Fin w → RodColumn h M) :
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (fun _ => 0)
      (Function.uncurry (Function.uncurry z)) =
    ∏ i, cylinderTransfer K g K h M (z i) (z (finRotate w i)) := by
  simp only [disorderedIsingWeight, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one]
  rw [← cylinderAction_exp, cylinderAction_eq_columnEnergy]
  simp only [Function.uncurry, axialCoupling, ite_self, cylinderTransfer, openKernel,
    Matrix.of_apply, ← Real.exp_add, ← Real.exp_sum]
  refine congrArg Real.exp ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Equiv.sum_comp (finRotate w) (fun i => columnEnergy K g K (z i))]
  ring

private theorem cylinderMarked_sum (K g : ℝ)
    (f q : RodColumn h M → ℝ) {r : ℕ} (x y : Fin w) (he : x.val + r = y.val) :
    let T := cylinderTransfer K g K h M
    (∑ σ : SpinConfig (GraphFKVertex (CylinderVertex w h) M),
      f (fun j t => σ ((x,j), t)) * q (fun j t => σ ((y,j), t)) *
        disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
          (graphFKCoupling M (cylinderCoupling K K K) g) (fun _ => 0) σ) =
      ∑ a, ∑ b, f a * q b * ((T ^ r) a b * (T ^ (w-r)) b a) := by
  dsimp only
  rw [← markedCycle _ _ _ _ _ he]
  let e := (Equiv.curry (CylinderVertex w h) (Fin (M+1)) Bool).trans
    (Equiv.curry (Fin w) (Fin h) (SlabTrace M))
  refine (Fintype.sum_equiv e.symm _ _ fun z => ?_).symm
  rw [← cylinderWeight_product]
  rfl

/-- Two time-zero spins a quarter period apart, with the partition
function restored, give transfer powers along the two complementary arcs. -/
theorem cylinderTwoPoint_quarter (K g : ℝ) (M : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (x y : CylinderVertex (4*r) (4*r)) (he : x.1.val + r = y.1.val) :
    let T := cylinderTransfer K g K (4*r) M
    disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g)
      (x, (0 : Fin (M+1))) (y, 0) * (T ^ (4*r)).trace =
      ∑ a : RodColumn (4*r) M, ∑ b : RodColumn (4*r) M,
        spin (a x.2 0) * spin (b y.2 0) * ((T ^ r) a b * (T ^ (3*r)) b a) := by
  intro T
  let W : SpinConfig (GraphFKVertex (CylinderVertex (4*r) (4*r)) M) → ℝ :=
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (fun _ => 0)
  have hZ : (∑ σ, W σ) = (T ^ (4*r)).trace := by
    have hpos : r < 4*r := by omega
    have hpow : T ^ (4*r) = T ^ r * T ^ (4*r-r) := by
      rw [← pow_add, Nat.add_sub_of_le hpos.le]
    rw [hpow]
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, one_mul] using
      cylinderMarked_sum (h := 4*r) (M := M) K g (fun _ => 1) (fun _ => 1) x.1 y.1 he
  have hpos := disorderedSpinNormalized_den_pos W (disorderedIsingWeight_pos _ _ _ _)
  rw [← hZ]
  unfold disorderedIsingZeroTwoPoint disorderedIsingMean disorderedLawMean
    disorderedSpinNormalized
  rw [Finset.sum_mul]
  have h := cylinderMarked_sum (h := 4*r) (M := M) K g
    (fun a => spin (a x.2 0)) (fun b => spin (b y.2 0)) x.1 y.1 he
  simp only [show 4*r-r = 3*r by omega] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_right_comm, div_mul_cancel₀ _ hpos.ne', mul_comm]

end TFIMCKG
