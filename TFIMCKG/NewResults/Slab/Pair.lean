module

public import TFIMCKG.NewResults.Slab.Replica
public import TFIMCKG.DisorderedBGDomain
import TFIMCKG.FKCouplingMonotonicity
import TFIMCKG.CriticalSimonSplit

/-!
# Two-spin comparisons for the orientation graphs

Use the actual zero-field Ising correlations for multigraphs, including
zero couplings. The replica identity proves nonnegativity of the
covariance of any two products of two spins.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (s d : E → V) {J P : E → ℝ}

theorem disorderedIsingZeroTwoPoint_eq_mean (J : E → ℝ) (a b : V) :
    disorderedIsingZeroTwoPoint s d J a b =
      disorderedLawMean (disorderedSpinNormalized (fkSpinWeight s d J))
        (fun x => spin (x a) * spin (x b)) := by
  unfold disorderedIsingZeroTwoPoint disorderedIsingMean
  have h : disorderedIsingWeight s d J (fun _ => 0) = fkSpinWeight s d J := by
    funext x
    simp [disorderedIsingWeight]
  rw [h]

theorem disorderedIsingZeroTwoPoint_mem_unit (hJ : ∀ e, 0 ≤ J e) (a b : V) :
    disorderedIsingZeroTwoPoint s d J a b ∈ Set.Icc (0:ℝ) 1 := by
  rw [disorderedZeroTwoPoint_eq_FK]
  have hw := fkFreeBondMarginal_nonneg s d J hJ
  have hZ := fkFreePartition_pos s d J hJ
  unfold fkConnectionProb fkFreeAverage
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hw x) (by dsimp only; split <;> norm_num)) hZ.le
  · apply (div_le_iff₀ hZ).mpr
    rw [one_mul]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hw x) (by dsimp only; split <;> norm_num)

theorem disorderedIsingZeroTwoPoint_comm (J : E → ℝ) (a b : V) :
    disorderedIsingZeroTwoPoint s d J a b = disorderedIsingZeroTwoPoint s d J b a := by
  rw [disorderedZeroTwoPoint_eq_FK, disorderedZeroTwoPoint_eq_FK, fkConnectionProb_symm]

theorem disorderedIsingZeroTwoPoint_self (hJ : ∀ e, 0 ≤ J e) (a : V) :
    disorderedIsingZeroTwoPoint s d J a a = 1 := by
  have h (x : E → Bool) : fkIntrinsicConnected s d x a a := Relation.EqvGen.refl _
  rw [disorderedZeroTwoPoint_eq_FK, fkConnectionProb, fkFreeAverage]
  simp only [h, ite_true, mul_one]
  exact div_self (fkFreePartition_pos s d J hJ).ne'

theorem disorderedIsingZeroTwoPoint_mono (hJ : ∀ e, 0 ≤ J e) (hle : ∀ e, J e ≤ P e) (a b : V) :
    disorderedIsingZeroTwoPoint s d J a b ≤ disorderedIsingZeroTwoPoint s d P a b := by
  rw [disorderedZeroTwoPoint_eq_FK, disorderedZeroTwoPoint_eq_FK]
  apply fkFreeAverage_coupling_mono s d J P hJ hle
  · intro x
    split <;> norm_num
  · intro x y h
    by_cases hx : fkIntrinsicConnected s d x a b
    · simp [hx,fkIntrinsicConnected_mono h hx]
    · simp only [ite_eq_right hx]
      split <;> norm_num

theorem disorderedIsingZeroTwoPoint_trans (hJ : ∀ e, 0 ≤ J e) (a b c : V) :
    disorderedIsingZeroTwoPoint s d J a b * disorderedIsingZeroTwoPoint s d J b c ≤
      disorderedIsingZeroTwoPoint s d J a c := by
  simp only [disorderedZeroTwoPoint_eq_FK]
  exact fkFreeAverage_connection_glue s d J hJ a b c (fun x => fkIntrinsicConnected s d x b c)
    (fun _ _ h hx => fkIntrinsicConnected_mono h hx) (fun _ h => h)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem replicaCoupling_nonneg (hJ : ∀ e, 0 ≤ J e) (c : SpinConfig V) (e : E) :
    0 ≤ replicaCoupling s d J c e := by
  unfold replicaCoupling
  split
  · exact mul_nonneg (by norm_num) (hJ e)
  · exact le_rfl

theorem disorderedLawCov_pair_nonneg (hJ : ∀ e, 0 ≤ J e) (a b x y : V) :
    0 ≤ disorderedLawCov (disorderedSpinNormalized (fkSpinWeight s d J))
      (fun z => spin (z a) * spin (z b)) (fun z => spin (z x) * spin (z y)) := by
  have hZ : 0 < ∑ z, fkSpinWeight s d J z :=
    disorderedSpinNormalized_den_pos _ fun _ => Finset.prod_pos fun _ _ => Real.exp_pos _
  apply nonneg_of_mul_nonneg_left _ (pow_pos hZ 2)
  rw [disorderedLawCov_mul_sq_eq_replicaMass]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => ?_)
  have h (i j) := (disorderedIsingZeroTwoPoint_mem_unit s d
    (replicaCoupling_nonneg s d hJ c) i j).1
  split
  · refine mul_nonneg (replicaMass_pos s d J c).le ?_
    split <;> exact mul_nonneg (h _ _) (h _ _)
  · exact le_rfl

/-- Pair the four spins in either order. This is the lower bound
needed when a spatial contact is inserted into a decoupled graph. -/
theorem disorderedIsingZeroTwoPoint_mul_le_cov_add
    (hJ : ∀ e, 0 ≤ J e) (a b x y : V) :
    disorderedIsingZeroTwoPoint s d J a x * disorderedIsingZeroTwoPoint s d J y b ≤
      disorderedLawCov (disorderedSpinNormalized (fkSpinWeight s d J))
        (fun z => spin (z a) * spin (z b)) (fun z => spin (z x) * spin (z y)) +
      disorderedIsingZeroTwoPoint s d J a b * disorderedIsingZeroTwoPoint s d J x y := by
  have h := disorderedLawCov_pair_nonneg s d hJ a x y b
  rw [disorderedLawCov, sub_nonneg] at h
  simp only [disorderedIsingZeroTwoPoint_eq_mean, disorderedLawCov, sub_add_cancel]
  refine h.trans_eq (congrArg _ ?_)
  funext z
  ac_rfl

end TFIMCKG
