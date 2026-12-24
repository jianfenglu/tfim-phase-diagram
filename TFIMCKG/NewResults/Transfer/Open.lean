module

public import TFIMCKG.NewResults.Walls.Forward
public import TFIMCKG.NewResults.Transfer.Positive

/-!
# Open chains of finite columns

K.3.2, L5591–5609. A chain with n gaps has n+1 variable
columns. Its two endpoint vectors include half the weight of each
endpoint. The left and right insertion functions can be arbitrary.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {X : Type}

/-- The full energy of an open chain including the endpoint fields. -/
def openEnergy (E : X → ℝ) (J : X → X → ℝ) (a b : X → ℝ)
    {n : ℕ} (z : Fin (n+1) → X) :=
  (∑ i, E (z i)) + (∑ i : Fin n, J (z i.castSucc) (z i.succ)) +
    (a (z 0) + b (z (Fin.last n)))

def openKernel (E : X → ℝ) (J : X → X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => Real.exp (E x / 2) * Real.exp (J x y) * Real.exp (E y / 2)

def openEnd (E a : X → ℝ) (x : X) := Real.exp (E x / 2 + a x)

variable (E : X → ℝ) (J : X → X → ℝ) (a b : X → ℝ)

theorem openEnergy_cons (n : ℕ) (x : X) (z : Fin (n+1) → X) :
    openEnergy E J a b (Fin.cons x z : Fin (n+2) → X) =
      E x + a x + openEnergy E J (J x) b z := by
  unfold openEnergy
  rw [Fin.sum_univ_succ (fun i : Fin (n+1) =>
    J ((Fin.cons x z : Fin (n+2) → X) i.castSucc) ((Fin.cons x z : Fin (n+2) → X) i.succ)),Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.castSucc_zero,Fin.castSucc_succ,Fin.cons_succ,← Fin.succ_last]
  ring

variable [Fintype X]

def openPartition (n : ℕ) :=
  ∑ z : Fin (n+1) → X, Real.exp (openEnergy E J a b z)

theorem openPartition_succ (n : ℕ) :
    openPartition E J a b (n+1) = ∑ x, Real.exp (E x + a x) * openPartition E J (J x) b n := by
  let e : X × (Fin (n+1) → X) ≃ (Fin (n+2) → X) := Fin.consEquiv (fun _ => X)
  rw [openPartition,← e.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [openPartition,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (congrArg Real.exp (openEnergy_cons E J a b n x z)).trans (Real.exp_add _ _)

theorem openPartition_zero :
    openPartition E J a b 0 = ∑ x, Real.exp (E x + (a x + b x)) := by
  let e : X ≃ (Fin 1 → X) := (Equiv.funUnique (Fin 1) X).symm
  refine Fintype.sum_equiv e.symm _ _ fun z => ?_
  simp [openEnergy,e,Equiv.funUnique]

theorem openPartition_pos [Nonempty X] (n : ℕ) : 0 < openPartition E J a b n :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

variable [DecidableEq X]

theorem openPartition_eq_sum (n : ℕ) :
    openPartition E J a b n =
      ∑ x, ∑ y, openEnd E a x * (openKernel E J ^ n) x y * openEnd E b y := by
  induction n generalizing a with
  | zero =>
    rw [openPartition_zero,pow_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [Matrix.one_apply_eq,mul_one,openEnd,openEnd,← Real.exp_add]
      congr 1
      ring
    · intro y _ hy
      simp [Matrix.one_apply_ne hy.symm]
    · simp
  | succ n ih =>
    rw [openPartition_succ,pow_succ']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    have he : Real.exp (E x + a x) * openEnd E (J x) y =
        openEnd E a x * openKernel E J x y := by
      simp only [openEnd,openKernel,Matrix.of_apply,← Real.exp_add]
      congr 1
      ring
    linear_combination ((openKernel E J ^ n) y z * openEnd E b z) * he

open scoped Matrix in
theorem openPartition_eq (n : ℕ) :
    openPartition E J a b n =
      openEnd E a ⬝ᵥ (openKernel E J ^ n) *ᵥ openEnd E b := by
  rw [openPartition_eq_sum]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

omit [Fintype X] [DecidableEq X] in
theorem openKernel_eq_end (x y : X) :
    openKernel E J x y = Real.exp (E x / 2) * openEnd E (J x) y := by
  rw [openKernel,Matrix.of_apply,openEnd,Real.exp_add]
  ring

theorem openPartition_left (x : X) (n : ℕ) :
    Real.exp (E x / 2) * openPartition E J (J x) b n =
      ((openKernel E J ^ (n+1)).mulVec (openEnd E b)) x := by
  rw [openPartition_eq,pow_succ', ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,openKernel_eq_end,mul_assoc]

theorem openPartition_both (hs : ∀ x y, J x y = J y x) (x y : X) (n : ℕ) :
    Real.exp (E x / 2) * openPartition E J (J x) (J y) n * Real.exp (E y / 2) =
      (openKernel E J ^ (n+2)) x y := by
  rw [openPartition_left,pow_succ _ (n+1),Matrix.mulVec,dotProduct,Finset.sum_mul,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc]
  congr 1
  rw [openKernel,Matrix.of_apply,openEnd,Real.exp_add,hs y z]

end TFIMCKG
