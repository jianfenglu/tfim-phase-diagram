module

public import TFIMCKG.NewResults.Transfer.Seam
import TFIMCKG.NewResults.Transfer.Torus
import TFIMCKG.NewResults.Aspect.Rotate

/-!
# Deleting horizontal seams of the space-time torus

Appendix J.5, p. 129, L5151–5155 and J.8.2, p. 135, L5300–5302.
The cuts separate rows while leaving the first spatial period and every
time bond intact. Spin sums use counting measure throughout.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

/-- The forward bonds crossing the line after row `i - 1` at every time.
Index `h` selects the periodic wrap, and index zero selects no bonds. -/
def horizontalRowSeam (w h M i : ℕ) :
    Set (GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M)
  | .inl (.inr (_,y),_) => y.val + 1 = i
  | _ => False

variable {w h d b M : ℕ}

@[simp] theorem horizontalRowSeam_mem_height (i : ℕ) (v : CylinderVertex w h) (t : Fin (M+1)) :
    Sum.inl (Sum.inr v,t) ∈ horizontalRowSeam w h M i ↔ v.2.val + 1 = i := by
  cases v
  rfl

@[simp] theorem horizontalRowSeam_notMem_width (i : ℕ) (v : CylinderVertex w h) (t : Fin (M+1)) :
    Sum.inl (Sum.inl v,t) ∉ horizontalRowSeam w h M i := fun h => h

@[simp] theorem horizontalRowSeam_notMem_time (i : ℕ) (v : GraphFKVertex (CylinderVertex w h) M) :
    Sum.inr v ∉ horizontalRowSeam w h M i := fun h => h

theorem horizontalRowSeam_disjoint (w h M : ℕ) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (horizontalRowSeam w h M i) (horizontalRowSeam w h M j) := by
  apply Set.disjoint_left.mpr
  rintro (⟨⟨x,y⟩ | ⟨x,y⟩,t⟩ | v) hi hj
  · exact hi
  · exact hne ((show y.val + 1 = i from hi).symm.trans hj)
  · exact hi

/-- A single horizontal cut opens the height direction. Swapping the
spatial axes takes it to the known column cut, including all time labels. -/
theorem fieldLogZ_horizontalRowSeam (K g : ℝ) (M w h i : ℕ) (hi : 1 ≤ i) (hih : i ≤ h) :
    fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (fun e => if e ∈ horizontalRowSeam w h M i then 0 else
        graphFKCoupling M (cylinderCoupling K K K) g e) 0 =
    cylinderLogZ K g K 0 M w h := by
  let j : Fin h := ⟨i - 1, by omega⟩
  have hj (y : Fin h) : y.val + 1 = i ↔ y = j := by
    rw [Fin.ext_iff]
    change _ ↔ y.val = i - 1
    omega
  rw [cylinderLogZ_swap, ← fieldLogZ_horizontalCut K g K M h w j]
  let v := Equiv.prodComm (Fin w) (Fin h)
  let e := (Equiv.sumCongr v v).trans (Equiv.sumComm _ _)
  unfold fieldLogZ
  refine congrArg Real.log (Fintype.sum_equiv
    ((orderedMeshVertexEquiv M v).arrowCongr (Equiv.refl Bool)) _ _ fun z => ?_)
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, fkSpinWeight]
  refine Fintype.prod_equiv (orderedMeshEdgeEquiv M v e) _ _ ?_
  rintro (⟨⟨x,y⟩ | ⟨x,y⟩,t⟩ | ⟨⟨x,y⟩,t⟩)
  · rw [ite_eq_right (horizontalRowSeam_notMem_width i (x,y) t),
      ite_eq_right (by exact Bool.false_ne_true)]
    rfl
  · have ha : Sum.inl (Sum.inr (x,y),t) ∈ horizontalRowSeam w h M i ↔ y = j := hj y
    have hb : horizontalCut j (orderedMeshEdgeEquiv M v e (.inl (.inr (x,y),t))) = true ↔
        y = j := decide_eq_true_iff
    simp only [ha, hb]
    rfl
  · rw [ite_eq_right (horizontalRowSeam_notMem_time i ((x,y),t)),
      ite_eq_right (by exact Bool.false_ne_true)]
    rfl

/-- Deleting the last seam sets the height wrap coupling to zero. -/
theorem fieldLogZ_horizontalRowSeam_last (K g : ℝ) (M w h : ℕ) :
    fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (fun e => if e ∈ horizontalRowSeam w h M h then 0 else
        graphFKCoupling M (cylinderCoupling K K K) g e) 0 =
    cylinderLogZ K g K 0 M w h := by
  unfold cylinderLogZ
  congr 1
  funext e
  rcases e with ⟨⟨x,y⟩ | ⟨x,y⟩,t⟩ | v
  · rw [ite_eq_right (horizontalRowSeam_notMem_width h (x,y) t)]
    rfl
  · by_cases hy : y.val + 1 = h <;>
      simp only [horizontalRowSeam_mem_height, hy, graphFKCoupling, cylinderCoupling,
        axialCoupling, ite_true, ite_false, zero_div]
  · rw [ite_eq_right (horizontalRowSeam_notMem_time h v)]
    rfl

/-- Split the row labels and preserve the column labels. -/
private def joinRows (w d b : ℕ) :
    CylinderVertex w d ⊕ CylinderVertex w b ≃ CylinderVertex w (d+b) :=
  (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv)

private def rowEdgeMap {n : ℕ} (f : Fin h → Fin n) :
    GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M →
    GraphFKEdge (CylinderVertex w n) (CylinderEdge w n) M :=
  let v := Prod.map id f
  Sum.map (Prod.map (Sum.map v v) id) (Prod.map v id)

/-- The edge list is partitioned by the source row. The wrap labels are
retained even when their coupling is zero. -/
private theorem prod_split_rows
    (F : GraphFKEdge (CylinderVertex w (d+b)) (CylinderEdge w (d+b)) M → ℝ) :
    (∏ e, F e) =
      (∏ e, F (rowEdgeMap (Fin.castAdd b) e)) *
        ∏ e, F (rowEdgeMap (Fin.natAdd d) e) := by
  let v := joinRows w d b
  let q : CylinderEdge w d ⊕ CylinderEdge w b ≃ CylinderEdge w (d+b) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr v v)
  let E : GraphFKEdge (CylinderVertex w d) (CylinderEdge w d) M ⊕
        GraphFKEdge (CylinderVertex w b) (CylinderEdge w b) M ≃
        GraphFKEdge (CylinderVertex w (d+b)) (CylinderEdge w (d+b)) M :=
    ((Equiv.sumSumSumComm _ _ _ _).trans
      (Equiv.sumCongr (Equiv.sumProdDistrib _ _ _).symm (Equiv.sumProdDistrib _ _ _).symm)).trans
        (orderedMeshEdgeEquiv M v q)
  rw [← E.prod_comp, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
  all_goals rintro (⟨v | v,t⟩ | ⟨v,t⟩) _ <;> rfl

/-- Within either block the weights agree edge by edge. Only the last
row can have a different successor in the large torus, and there the
bond has zero coupling in both products. -/
private theorem rowEdge_factor (K g : ℝ) (f : Fin h → Fin (d+b)) (a : ℕ)
    (hf : ∀ y, (f y).val = a + y.val)
    (hcut : ∀ y, (f y).val + 1 = d ∨ (f y).val + 1 = d+b ↔ y.val + 1 = h)
    (z : SpinConfig (GraphFKVertex (CylinderVertex w (d+b)) M))
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    let u := rowEdgeMap f e
    let r : SpinConfig (GraphFKVertex (CylinderVertex w h) M) :=
      fun v => z ((v.1.1, f v.1.2),v.2)
    Real.exp ((if u ∈ horizontalRowSeam w (d+b) M d ∪ horizontalRowSeam w (d+b) M (d+b)
        then 0 else graphFKCoupling M (cylinderCoupling K K K) g u) *
      spin (z (graphFKSrc cylinderSrc u)) * spin (z (graphFKDst cylinderDst u))) =
    Real.exp (graphFKCoupling M (cylinderCoupling K K 0) g e *
      spin (r (graphFKSrc cylinderSrc e)) * spin (r (graphFKDst cylinderDst e))) := by
  dsimp only
  rcases e with ⟨⟨x,y⟩ | ⟨x,y⟩,t⟩ | ⟨⟨x,y⟩,t⟩
  · rw [ite_eq_right (by rintro (h | h) <;> exact h)]
    rfl
  · have hc : rowEdgeMap f (.inl (.inr (x,y),t)) ∈
        horizontalRowSeam w (d+b) M d ∪ horizontalRowSeam w (d+b) M (d+b) ↔
        y.val + 1 = h := hcut y
    by_cases hy : y.val + 1 = h
    · rw [ite_eq_left (hc.mpr hy)]
      simp only [graphFKCoupling, cylinderCoupling, axialCoupling, hy, ite_true,
        zero_div, zero_mul]
    · have hn : (f y).val + 1 ≠ d+b := fun he => hy ((hcut y).mp (.inr he))
      have hr : finRotate (d+b) (f y) = f (finRotate h y) := by
        apply Fin.ext
        rw [finRotate_val_eq_mod, Nat.mod_eq_of_lt (by omega : (f y).val + 1 < d+b),
          hf, hf, finRotate_val_eq_mod, Nat.mod_eq_of_lt (by omega : y.val + 1 < h),
          Nat.add_assoc]
      rw [ite_eq_right (mt hc.mp hy)]
      change Real.exp (axialCoupling K K (f y) / _ * spin (z ((x,f y),t)) *
          spin (z ((x,finRotate (d+b) (f y)),t))) =
        Real.exp (axialCoupling K 0 y / _ * spin (z ((x,f y),t)) *
          spin (z ((x,f (finRotate h y)),t)))
      simp only [axialCoupling, ite_self, hy, ite_false, hr]
  · rw [ite_eq_right (by rintro (h | h) <;> exact h)]
    rfl

/-- Deleting both seams gives independent cylinders of heights `d` and `b`.
All sites remain in the spin sum, so the factorization is exact. -/
theorem fieldLogZ_horizontalRowSeam_union (K g : ℝ) (M w d b : ℕ) :
    fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (fun e => if e ∈ horizontalRowSeam w (d+b) M d ∪ horizontalRowSeam w (d+b) M (d+b)
        then 0 else graphFKCoupling M (cylinderCoupling K K K) g e) 0 =
    cylinderLogZ K g K 0 M w d + cylinderLogZ K g K 0 M w b := by
  let v := (Equiv.sumProdDistrib (CylinderVertex w d) (CylinderVertex w b) (Fin (M+1))).symm.trans
    (orderedMeshVertexEquiv M (joinRows w d b))
  let p := (v.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  unfold cylinderLogZ fieldLogZ
  rw [← Real.log_mul (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne'
      (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne',
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine congrArg Real.log (Fintype.sum_equiv p _ _ fun z => ?_)
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, fkSpinWeight]
  rw [prod_split_rows]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · exact rowEdge_factor K g (Fin.castAdd b) 0
      (fun y => by rw [Fin.val_castAdd, Nat.zero_add])
      (fun y => by rw [Fin.val_castAdd]; omega) z e
  · exact rowEdge_factor K g (Fin.natAdd d) d (Fin.val_natAdd d)
      (fun y => by rw [Fin.val_natAdd]; omega) z e

end TFIMCKG
