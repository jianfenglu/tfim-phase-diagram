module

public import TFIMCKG.NewResults.Transfer.Column
public import TFIMCKG.NewResults.Mask.Double
import TFIMCKG.OrderedTrotterSeam

/-!
# Transverse transfer on a strip and its unsigned double cover

Appendix K.2–K.3.1, pp. 147–148, L5557–5558 and L5570–5577. The transfer
runs along the periodic height. Each sheet has one open path, and only
its final bond can cross to the other sheet. Summing both crossed paths
gives the trace at doubled height, with the same field on each sheet.
-/

public noncomputable section
namespace TFIMCKG

variable {w h M : ℕ}

/-- Energy of one row of rods, with free ends and fields on both end rods. -/
@[expose] def rowEnergy (K g a r : ℝ) (x : RodColumn w M) :=
  columnEnergy K g 0 x +
    (∑ i, if i.val = 0 then traceField K (x i) * a else 0) +
    ∑ i, if i.val + 1 = w then traceField K (x i) * r else 0

/-- Swap sheets only at the height seam, at every time and every width coordinate. -/
@[expose] def transverseSwap (w h M : ℕ) :
    GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M → Bool
  | .inl (.inr (_, j), _) => decide (j.val + 1 = h)
  | _ => false

section Paths

variable {X : Type} (E : X → ℝ) (J : X → X → ℝ)

private def seamNext (z t : Fin h → X) (j : Fin h) :=
  if j.val + 1 = h then t (finRotate h j) else z (finRotate h j)

private def seamAction (z t : Fin h → X) :=
  (∑ j, E (z j)) + ∑ j, J (z j) (seamNext z t j)

private theorem seamNext_cons (x y : X) (z t : Fin h → X) :
    seamNext (Fin.cons x z) (Fin.cons y t) = Fin.snoc z y := by
  funext j
  cases j using Fin.lastCases with
  | last => simp only [seamNext, Fin.val_last, ↓reduceIte, finRotate_last, Fin.cons_zero,
      Fin.snoc_last]
  | cast j =>
    have hs : finRotate (h+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    have hn : j.val + 1 ≠ h+1 := by omega
    simp only [seamNext, Fin.val_castSucc, hn, ↓reduceIte, hs, Fin.cons_succ, Fin.snoc_castSucc]

/-- The two half-energies at the ends account for the difference between
one sheet's action and the path with a specified terminal row. -/
private theorem exp_seamAction_cons (x y : X) (z t : Fin h → X) :
    Real.exp (seamAction E J (Fin.cons x z) (Fin.cons y t)) =
      matrixPathWeight (openKernel E J) h x y z * Real.exp (E x / 2 - E y / 2) := by
  have hp : matrixPathWeight (openKernel E J) h x y z =
      ∏ j : Fin (h+1), openKernel E J (Fin.cons (α := fun _ => X) x z j)
        (Fin.snoc (α := fun _ => X) z y j) := by
    rw [matrixPathWeight_eq_openProduct]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.cons_succ, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
  rw [seamAction, seamNext_cons, hp]
  simp only [openKernel, Matrix.of_apply, ← Real.exp_add, ← Real.exp_sum]
  refine congrArg Real.exp ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Fin.sum_univ_succ (fun i => E (Fin.cons (α := fun _ => X) x z i)),
    Fin.sum_univ_castSucc (fun i => E (Fin.snoc (α := fun _ => X) z y i))]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  ring

variable [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem sum_cons_rows (n : ℕ) (F : (Fin (n+1) → X) → ℝ) :
    (∑ z, F z) = ∑ x : X, ∑ z : Fin n → X, F (Fin.cons x z) := by
  let e : X × (Fin n → X) ≃ (Fin (n+1) → X) := Fin.consEquiv (fun _ => X)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Closing a path by an energy-preserving map gives a sum over the
corresponding entries of the transfer power. -/
theorem sum_exp_eq_sum_openKernel_pow (n : ℕ) (F : X → X) (hF : ∀ x, E (F x) = E x) :
    (∑ z : Fin (n+1) → X, Real.exp ((∑ i, E (z i)) + ∑ i, J (z i)
      (if i.val + 1 = n+1 then F (z (finRotate (n+1) i)) else z (finRotate (n+1) i)))) =
      ∑ x, (openKernel E J ^ (n+1)) x (F x) := by
  change (∑ z : Fin (n+1) → X, Real.exp (seamAction E J z (F ∘ z))) = _
  rw [sum_cons_rows]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [matrix_pow_apply_eq_sum_paths]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.comp_cons, exp_seamAction_cons, hF, sub_self, Real.exp_zero, mul_one]

private theorem sum_exp_seamAction (n : ℕ) :
    (∑ z : Fin (n+1) → X, Real.exp (seamAction E J z z)) =
      (openKernel E J ^ (n+1)).trace :=
  sum_exp_eq_sum_openKernel_pow E J n id (fun _ => rfl)

private theorem sum_exp_seamAction_pair (n : ℕ) :
    (∑ z : Fin (n+1) → X, ∑ t : Fin (n+1) → X,
      Real.exp (seamAction E J z t) * Real.exp (seamAction E J t z)) =
      (openKernel E J ^ ((n+1) + (n+1))).trace := by
  rw [sum_cons_rows, pow_add, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [sum_cons_rows (X := X) n]
  rw [Finset.sum_comm, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [matrix_pow_apply_eq_sum_paths, matrix_pow_apply_eq_sum_paths, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  rw [exp_seamAction_cons, exp_seamAction_cons, mul_mul_mul_comm, ← Real.exp_add,
    sub_add_sub_cancel, sub_self, Real.exp_zero, mul_one]

end Paths

section Sheets

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)
  (J : E → ℝ) (p : E → Bool) (f : V → ℝ)

/-- Bonds leaving the first sheet, and fields on that sheet. -/
private def sheetAction (x y : SpinConfig V) :=
  (∑ e, J e * spin (x (s e)) * spin (if p e then y (d e) else x (d e))) +
    ∑ i, f i * spin (x i)

private theorem exp_sheetAction_self (x : SpinConfig V) :
    Real.exp (sheetAction s d J p f x x) = disorderedIsingWeight s d J f x := by
  simp only [sheetAction, ite_self, Real.exp_add, disorderedIsingWeight,
    fkSpinWeight, ← Real.exp_sum]

private theorem sheetPairWeight_eq_exp_sheetAction (x y : SpinConfig V) :
    sheetPairWeight s d J p f 0 x y =
      Real.exp (sheetAction s d J p f x y) * Real.exp (sheetAction s d J p f y x) := by
  simp only [sheetPairWeight, sheetAction, ← Real.exp_add, Pi.zero_apply, add_zero, sub_zero,
    mul_add, ← mul_assoc, Finset.sum_add_distrib]
  exact congrArg Real.exp (add_add_add_comm _ _ _ _)

end Sheets

/-- A spin at spatial site `(i,j)` and time `u` is the `u`-th spin of rod `i` in row `j`. -/
private def rowEquiv (w h M : ℕ) :
    (Fin h → RodColumn w M) ≃ SpinConfig (GraphFKVertex (CylinderVertex w h) M) where
  toFun z v := z v.1.2 v.1.1 v.2
  invFun x j i u := x ((i,j),u)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem stripField_sum_rows (K a r : ℝ) (z : Fin h → RodColumn w M) :
    (∑ v, (a • stripField K false + r • stripField K true :
      GraphFKVertex (CylinderVertex w h) M → ℝ) v * spin (rowEquiv w h M z v)) =
      (∑ j, ∑ i, if i.val = 0 then traceField K (z j i) * a else 0) +
      ∑ j, ∑ i, if i.val + 1 = w then traceField K (z j i) * r else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  · by_cases hi : i.val = 0 <;> simp [stripField, hi, traceField, Finset.sum_mul, rowEquiv]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · by_cases hi : i.val + 1 = w <;> simp [stripField, hi, traceField, Finset.sum_mul, rowEquiv]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sheetAction_eq_seamAction (K g X a r : ℝ) (z t : Fin h → RodColumn w M) :
    sheetAction (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap w h M)
      (a • stripField K false + r • stripField K true) (rowEquiv w h M z) (rowEquiv w h M t) =
      seamAction (fun x => columnEnergy K g X x +
        (∑ i, if i.val = 0 then traceField K (x i) * a else 0) +
        ∑ i, if i.val + 1 = w then traceField K (x i) * r else 0) (columnPair K) z t := by
  have hc (j : Fin h) : axialCoupling K K j = K := ite_self K
  have hs (i : Fin w) (j : Fin h) (u : Fin (M+1)) :
      (if j.val + 1 = h then t (finRotate h j) i u else z (finRotate h j) i u) =
        seamNext z t j i u := by
    unfold seamNext
    split <;> rfl
  rw [sheetAction, stripField_sum_rows, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := CylinderVertex w h)]
  simp only [Fintype.sum_prod_type (α₁ := Fin w) (α₂ := Fin h), graphFKSrc, graphFKDst,
    graphFKCoupling, cylinderSrc, cylinderDst, cylinderCoupling, Sum.elim_inl, Sum.elim_inr,
    id_eq, hc, transverseSwap, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    rowEquiv, Equiv.coe_fn_mk, hs]
  change ((∑ i, ∑ j, traceProduct (axialCoupling K X i) (z j i) (z j (finRotate w i))) +
    (∑ i, ∑ j, traceProduct K (z j i) (seamNext z t j i)) +
    (∑ i, ∑ j, rodTimeAction g (z j i))) + _ = _
  have swap (F : Fin w → Fin h → ℝ) : (∑ i, ∑ j, F i j) = ∑ j, ∑ i, F i j := Finset.sum_comm
  simp only [swap, seamAction, columnEnergy, columnPair, Finset.sum_add_distrib]
  ring

/-- The full strip partition function is the trace of the height transfer.
The spin sum uses counting measure, just as the matrix product does. -/
theorem fieldLogZ_eq_log_trace_rowEnergy (hh : 1 ≤ h) (K g : ℝ) (M w : ℕ) (a r : ℝ) :
    fieldLogZ (graphFKSrc (cylinderSrc (w := w) (h := h))) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K 0 K) g)
      (a • stripField K false + r • stripField K true) =
      Real.log ((openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K) ^ h).trace) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [fieldLogZ, ← sum_exp_seamAction]
  refine congrArg Real.log (Eq.symm (Fintype.sum_equiv (rowEquiv w (n+1) M) _ _ fun z => ?_))
  exact (congrArg Real.exp (sheetAction_eq_seamAction K g 0 a r z z).symm).trans
    (exp_sheetAction_self _ _ _ _ _ _)

/-- The width seam stays within each row when the height seam crosses
between replicas. Its strength `X` may be zero, positive or negative. -/
theorem sheetPartition_eq_trace_transverseSwap (hh : 1 ≤ h) (K g X : ℝ) (M w : ℕ) (a r : ℝ) :
    sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X K) g) (transverseSwap w h M)
      (a • stripField K false + r • stripField K true) 0 =
      (openKernel (fun x : RodColumn w M => columnEnergy K g X x +
        (∑ i, if i.val = 0 then traceField K (x i) * a else 0) +
        ∑ i, if i.val + 1 = w then traceField K (x i) * r else 0)
        (columnPair K) ^ (h + h)).trace := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [sheetPartition, ← sum_exp_seamAction_pair]
  symm
  refine Fintype.sum_equiv (rowEquiv w (n+1) M) _ _ fun z =>
    Fintype.sum_equiv (rowEquiv w (n+1) M) _ _ fun t => ?_
  rw [sheetPairWeight_eq_exp_sheetAction, sheetAction_eq_seamAction, sheetAction_eq_seamAction]

/-- Crossing just the height seam of two replicas with identical fields
produces one period of length `h + h`. -/
theorem sheetPartition_eq_trace_rowEnergy (hh : 1 ≤ h) (K g : ℝ) (M w : ℕ) (a r : ℝ) :
    sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K 0 K) g) (transverseSwap w h M)
      (a • stripField K false + r • stripField K true) 0 =
      (openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K) ^ (h + h)).trace :=
  sheetPartition_eq_trace_transverseSwap hh K g 0 M w a r

end TFIMCKG
