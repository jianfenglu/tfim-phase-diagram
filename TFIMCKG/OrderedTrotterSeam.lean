module

public import TFIMCKG.OrderedTrotterKernel
public import TFIMCKG.OrderedClassicalBorn
public import Mathlib.Algebra.BigOperators.Fin

/-! Exact finite cyclic-time Trotter seam representation. This module concerns
finite product matrices; the Lie–Trotter limit and continuum FK estimates
are separate. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix BigOperators

section MatrixPaths

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- Weight of an open matrix path with `n` intermediate vertices. -/
def matrixPathWeight (A : Matrix α α R) :
    (n : ℕ) → α → α → (Fin n → α) → R
  | 0, u, v, _ => A u v
  | n + 1, u, v, w => A u (w 0) * matrixPathWeight A n (w 0) v (Fin.tail w)

set_option maxHeartbeats 900000 in
/-- Canonical finite expansion of every entry of a positive matrix power
in terms of all intermediate configurations, each exactly once. -/
theorem matrix_pow_apply_eq_sum_paths (A : Matrix α α R) (n : ℕ) (u v : α) :
    (A ^ (n + 1)) u v = ∑ w : Fin n → α, matrixPathWeight A n u v w := by
  classical
  induction n generalizing u with
  | zero => simp [matrixPathWeight]
  | succ n ih =>
    calc
      _ = ∑ a : α, ∑ q : Fin n → α, A u a * matrixPathWeight A n a v q := by
        rw [pow_succ', Matrix.mul_apply]
        simp_rw [ih, Finset.mul_sum]
      _ = ∑ p : α × (Fin n → α), A u p.1 * matrixPathWeight A n p.1 v p.2 :=
        (Fintype.sum_prod_type (fun p : α × (Fin n → α) =>
          A u p.1 * matrixPathWeight A n p.1 v p.2)).symm
      _ = _ := by
        let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
          Fin.consEquiv (fun _ => α)
        exact Fintype.sum_equiv e _ _ (fun p => by simp [matrixPathWeight, e, Fin.consEquiv])

omit [Fintype α] [DecidableEq α] in
private theorem snoc_tail_eq {n : ℕ} (w : Fin (n + 1) → α) (v : α) :
    Fin.tail (Fin.snoc (α := fun _ => α) w v) = Fin.snoc (α := fun _ => α) (Fin.tail w) v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.tail, Fin.succ_last]
  · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    change Fin.snoc (α := fun _ => α) w v j.castSucc.succ =
      Fin.snoc (α := fun _ => α) (Fin.tail w) v j.castSucc
    rw [he, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

omit [Fintype α] [DecidableEq α] in
/-- The recursively enumerated path uses the consecutive links of the actual
finite ordered path; the endpoint append is not a new summed variable. -/
theorem matrixPathWeight_eq_openProduct (A : Matrix α α R)
    (n : ℕ) (u v : α) (w : Fin n → α) :
    matrixPathWeight A n u v w =
      ∏ i : Fin (n + 1),
        A (Fin.cons (α := fun _ => α) u (Fin.snoc (α := fun _ => α) w v) i.castSucc) (Fin.cons (α := fun _ => α) u (Fin.snoc (α := fun _ => α) w v) i.succ) := by
  induction n generalizing u with
  | zero =>
    simp [matrixPathWeight, Fin.snoc_zero]
  | succ n ih =>
    rw [matrixPathWeight, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    have hz : (Fin.snoc (α := fun _ => α) w v) 0 = w 0 := by
      change Fin.snoc (α := fun _ => α) w v ((0 : Fin (n + 1)).castSucc) = w 0
      rw [Fin.snoc_castSucc]
    rw [hz, ih]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Fin.succ_castSucc]
    simp only [Fin.cons_succ]
    have htail : Fin.snoc (α := fun _ => α) w v = Fin.cons (α := fun _ => α) (w 0) (Fin.snoc (α := fun _ => α) (Fin.tail w) v) := by
      rw [← snoc_tail_eq]
      calc
        _ = Fin.cons (α := fun _ => α) (Fin.snoc (α := fun _ => α) w v 0)
            (Fin.tail (Fin.snoc (α := fun _ => α) w v)) :=
          (Fin.cons_self_tail _).symm
        _ = _ := by rw [hz]
    rw [htail, Fin.cons_succ]

private theorem fin_castSucc_add_one (n : ℕ) (i : Fin n) :
    i.castSucc + (1 : Fin (n + 1)) = i.succ := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ]
  have hi := i.isLt
  have ho : (1 : Fin (n + 1)).val = 1 := by
    change 1 % (n + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [ho, Nat.mod_eq_of_lt (by omega)]

private theorem fin_last_add_one (n : ℕ) : (Fin.last n + 1 : Fin (n + 1)) = 0 := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_last, Fin.val_zero]
  by_cases h : n = 0
  · subst n
    decide
  · have ho : (1 : Fin (n + 1)).val = 1 := by
      change 1 % (n + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [ho, Nat.mod_self]

omit [Fintype α] [DecidableEq α] in
/-- Closed path product with the physical time successor modulo the mesh
period, including the last-to-first bond. -/
theorem matrixPathWeight_eq_cyclicProduct (A : Matrix α α R)
    (n : ℕ) (u : α) (w : Fin n → α) :
    matrixPathWeight A n u u w =
      ∏ i : Fin (n + 1), A (Fin.cons (α := fun _ => α) u w i) (Fin.cons (α := fun _ => α) u w (i + 1)) := by
  rw [matrixPathWeight_eq_openProduct, Fin.cons_snoc_eq_snoc_cons]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.snoc_castSucc]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [fin_last_add_one]
    simp [Fin.succ_last]
  · have he : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [fin_castSucc_add_one, he, Fin.snoc_castSucc]

/-- Exact diagonal matrix power as the sum over cyclic paths with a fixed
first slice. Thus both orientation and number of steps are fixed. -/
theorem matrix_pow_diag_eq_cyclic_sum (A : Matrix α α R) (n : ℕ) (u : α) :
    (A ^ (n + 1)) u u =
      ∑ w : Fin n → α, ∏ i : Fin (n + 1), A (Fin.cons (α := fun _ => α) u w i) (Fin.cons (α := fun _ => α) u w (i + 1)) := by
  simp_rw [matrix_pow_apply_eq_sum_paths, matrixPathWeight_eq_cyclicProduct]

end MatrixPaths


/-- Each finite space–time spin assignment is exactly a trajectory of seam
spin configurations. Neither boundary condition duplicates any spatial site. -/
def fkTrotterTrajectoryEquiv (L M : ℕ) :
    (Fin (M + 1) → SpinConfig (Site L)) ≃ (FKTrotterVertex L M → Bool) where
  toFun r v := r v.2 v.1
  invFun s t x := s (x, t)
  left_inv := by intro r; rfl
  right_inv := by intro s; rfl

/-- One real Ising link for a full spatial configuration at two adjacent
imaginary-time slices. The spatial bonds are attributed to the first slice. -/
def fkTrotterLinkWeight (L M : ℕ) (b : Boundary) (K g : ℝ)
    (r s : SpinConfig (Site L)) : ℝ :=
  Real.exp ((K / ((M + 1 : ℕ) : ℝ)) * bondSum b r) *
    ∏ x : Site L, Real.exp (trotterTemporalIsing (g / ((M + 1 : ℕ) : ℝ)) *
      spin (r x) * spin (s x))

/-- Cyclic product of real single-link weights reproduces the actual
finite Trotter Ising Boltzmann weight, including both boundary types. -/
theorem fkTrotterSpinWeight_eq_linkProd (L M : ℕ) (b : Boundary) (K g : ℝ)
    (r : Fin (M + 1) → SpinConfig (Site L)) :
    fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g)
      (fkTrotterTrajectoryEquiv L M r) =
      ∏ i : Fin (M + 1), fkTrotterLinkWeight L M b K g (r i) (r (i + 1)) := by
  classical
  unfold fkSpinWeight fkTrotterLinkWeight
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
    Finset.prod_mul_distrib]
  simp only [fkTrotterSrc, fkTrotterDst, fkTrotterCoupling, fkTrotterTrajectoryEquiv,
    Equiv.coe_fn_mk, trotterTemporalIsing]
  congr 1
  · rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    exact fkSpatialSpinWeight_eq_boltzmann L b (K / ((M + 1 : ℕ) : ℝ)) (r i)
  · rw [Finset.prod_comm]

/-- Finite temporal scalar per link, common to all oriented paths. -/
def tfimTrotterLinkConstant (L M : ℕ) (g : ℝ) : ℝ :=
  trotterTemporalPrefactor (g / ((M + 1 : ℕ) : ℝ)) ^ Fintype.card (Site L)

/-- The full scalar appears once per step; each link is the exact matrix
kernel, rather than a separate surrogate dynamics. -/
theorem tfimTrotterTraceProduct_eq_spinWeight (L M : ℕ) (b : Boundary) (K g : ℝ)
    (hg : 0 < g) (r : Fin (M + 1) → SpinConfig (Site L)) :
    (∏ i : Fin (M + 1), tfimTrotterTransfer L M b K g (r i) (r (i + 1))) =
      ((tfimTrotterLinkConstant L M g ^ (M + 1) *
        fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g)
          (fkTrotterTrajectoryEquiv L M r) : ℝ) : ℂ) := by
  rw [fkTrotterSpinWeight_eq_linkProd L M b K g r]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
  have h (i : Fin (M + 1)) :
      tfimTrotterTransfer L M b K g (r i) (r (i + 1)) =
        (tfimTrotterLinkConstant L M g : ℂ) *
          (fkTrotterLinkWeight L M b K g (r i) (r (i + 1)) : ℂ) := by
    rw [tfimTrotterTransfer_apply L M b K g hg]
    exact Complex.ofReal_mul _ _
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]


private theorem sum_paths_fix_head {α R : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid R] (M : ℕ) (u : α) (f : (Fin (M + 1) → α) → R) :
    (∑ q : Fin M → α, f (Fin.cons (α := fun _ => α) u q)) =
      ∑ r : Fin (M + 1) → α, if r 0 = u then f r else 0 := by
  classical
  let e : α × (Fin M → α) ≃ (Fin (M + 1) → α) := Fin.consEquiv (fun _ => α)
  calc
    _ = ∑ p : α × (Fin M → α), if p.1 = u then f (e p) else 0 := by
      rw [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single u]
      · simp [e, Fin.consEquiv]
      · intro j _ hj
        simp [hj]
      · simp
    _ = _ := by
      apply Fintype.sum_equiv e
      intro p
      simp [e, Fin.consEquiv]

/-- The exact finite matrix approximation, using `M+1` full steps. -/
def tfimTrotterFiniteWeight (L M : ℕ) (b : Boundary) (K g : ℝ) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  (tfimTrotterTransfer L M b K g) ^ (M + 1)

/-- Spin Boltzmann weight for the actual finite graph with no pins. -/
def fkTrotterSpinWeight (L M : ℕ) (b : Boundary) (K g : ℝ)
    (s : FKTrotterVertex L M → Bool) : ℝ :=
  fkSpinWeight (fkTrotterSrc (b := b)) fkTrotterDst (fkTrotterCoupling K g) s

/-- Partition function of the exact finite Trotter spin model. -/
def fkTrotterSpinPartition (L M : ℕ) (b : Boundary) (K g : ℝ) : ℝ :=
  ∑ s : FKTrotterVertex L M → Bool, fkTrotterSpinWeight L M b K g s

/-- Unnormalized time-zero spin marginal of the exact finite Trotter law. -/
def fkTrotterSeamNumerator (L M : ℕ) (b : Boundary) (K g : ℝ)
    (z : SpinConfig (Site L)) : ℝ :=
  ∑ s : FKTrotterVertex L M → Bool,
    if fkTrotterSeam s = z then fkTrotterSpinWeight L M b K g s else 0

/-- The unnormalized diagonal of the literal finite Trotter matrix power
is the finite spin seam numerator, with the exact common scalar. -/
theorem tfimTrotterFiniteWeight_diag_re_eq_seamNumerator
    (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g) (z : SpinConfig (Site L)) :
    (tfimTrotterFiniteWeight L M b K g z z).re =
      tfimTrotterLinkConstant L M g ^ (M + 1) * fkTrotterSeamNumerator L M b K g z := by
  classical
  rw [tfimTrotterFiniteWeight, matrix_pow_diag_eq_cyclic_sum, Complex.re_sum]
  simp_rw [tfimTrotterTraceProduct_eq_spinWeight L M b K g hg]
  simp only [Complex.ofReal_re, ← Finset.mul_sum]
  congr 1
  unfold fkTrotterSeamNumerator
  calc
    _ = ∑ r : Fin (M + 1) → SpinConfig (Site L),
        if r 0 = z then
          fkTrotterSpinWeight L M b K g (fkTrotterTrajectoryEquiv L M r) else 0 :=
      sum_paths_fix_head M z
        (fun r => fkTrotterSpinWeight L M b K g (fkTrotterTrajectoryEquiv L M r))
    _ = _ := by
      apply Fintype.sum_equiv (fkTrotterTrajectoryEquiv L M)
      intro r
      rfl

/-- Exact finite Trotter matrix partition function. -/
theorem tfimTrotterFiniteWeight_trace_eq_spinPartition
    (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g) :
    (tfimTrotterFiniteWeight L M b K g).trace.re =
      tfimTrotterLinkConstant L M g ^ (M + 1) * fkTrotterSpinPartition L M b K g := by
  classical
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum,
    tfimTrotterFiniteWeight_diag_re_eq_seamNumerator L M b K g hg, ← Finset.mul_sum]
  congr 1
  unfold fkTrotterSeamNumerator fkTrotterSpinPartition
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun s _ => by simp)

/-- Every finite normalized diagonal matrix entry equals the correctly
normalized finite Ising seam mass on the actual space–time graph. No
operator limit or positivity of the unsymmetrized transfer is required. -/
theorem tfimTrotterFiniteWeight_normalized_diag_eq_seamMass
    (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g) (z : SpinConfig (Site L)) :
    (tfimTrotterFiniteWeight L M b K g z z).re /
      (tfimTrotterFiniteWeight L M b K g).trace.re =
    fkTrotterSeamNumerator L M b K g z / fkTrotterSpinPartition L M b K g := by
  rw [tfimTrotterFiniteWeight_diag_re_eq_seamNumerator L M b K g hg,
    tfimTrotterFiniteWeight_trace_eq_spinPartition L M b K g hg,
    mul_div_mul_left]
  exact pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne')


/-- The finite Trotter spin partition is strictly positive, independently of
whether the unsymmetrized transfer matrix is itself Hermitian. -/
theorem fkTrotterSpinPartition_pos (L M : ℕ) (b : Boundary) (K g : ℝ) :
    0 < fkTrotterSpinPartition L M b K g := by
  unfold fkTrotterSpinPartition
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro s _
  exact Finset.prod_pos (fun _ _ => Real.exp_pos _)

/-- The normalized finite Trotter diagonal is the *measured seam* marginal
in the exact finite Edwards–Sokal joint law. -/
theorem tfimTrotterFiniteWeight_normalized_diag_eq_fkJoint
    (L M : ℕ) (b : Boundary) (K g : ℝ) (hg : 0 < g) (z : SpinConfig (Site L)) :
    (tfimTrotterFiniteWeight L M b K g z z).re /
      (tfimTrotterFiniteWeight L M b K g).trace.re =
    fkJointSpinAverage (fkTrotterSrc (M := M) (b := b)) fkTrotterDst (fkTrotterCoupling K g)
      (fun s : FKTrotterVertex L M → Bool => if fkTrotterSeam s = z then (1 : ℝ) else 0) := by
  classical
  rw [tfimTrotterFiniteWeight_normalized_diag_eq_seamMass L M b K g hg]
  let src := fkTrotterSrc (L := L) (M := M) (b := b)
  let dst := fkTrotterDst (L := L) (M := M) (b := b)
  let J := fkTrotterCoupling (L := L) (M := M) (b := b) K g
  let F : (FKTrotterVertex L M → Bool) → ℝ :=
    fun s => if fkTrotterSeam s = z then 1 else 0
  calc
    _ = (∑ s, F s * fkTrotterSpinWeight L M b K g s) /
        fkTrotterSpinPartition L M b K g := by
      unfold fkTrotterSeamNumerator
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : fkTrotterSeam s = z <;> simp [F, hs]
    _ = fkJointSpinAverage src dst J F := by
      unfold fkTrotterSpinPartition fkJointSpinAverage fkTrotterSpinWeight
      convert fkSpinExpectation_eq_joint src dst J F using 2 <;>
        apply Finset.sum_congr (by ext i; simp) <;> intro i hi <;> rfl

end TFIMCKG
