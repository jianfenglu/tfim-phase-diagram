module

public import TFIMCKG.NewResults.Wire.Packing
public import TFIMCKG.NewResults.Local.Ray

/-!
# Separated trials along a reaching arm

Appendix J.9.3, p. 140, L5391–5396. A connected arm must cross
each intermediate square. Taking squares at regularly spaced radii
gives disjoint trial boxes without requiring an ordering of the arm.
-/

public section
namespace TFIMCKG.Wire
open scoped Classical Fin.NatCast

variable {w n s : ℕ} [NeZero w] [NeZero n] {z : CylinderVertex w n}
    {A : Set (CylinderVertex w n)}

private theorem dst_mem_box_one (e : CylinderEdge w n) :
    cylinderDst e ∈ centeredBox (cylinderSrc e) 1 := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [cylinderDst,cylinderSrc,Sum.elim_inl,Sum.elim_inr,id_eq,centeredBox,
      Set.mem_ofPred_eq,finRotate_apply,add_sub_cancel_left,sub_self,Fin.val_zero,
      Fin.val_one',Nat.zero_le,true_or,true_and,and_true] <;>
    exact Or.inl (Nat.mod_le _ _)

/-- Either orientation of a spatial step enlarges the radius by at most two,
including a step backwards from a radius-zero singleton. -/
theorem centeredBox_neighbor (e : CylinderEdge w n) :
    (cylinderSrc e ∈ centeredBox z s → cylinderDst e ∈ centeredBox z (s+2)) ∧
    (cylinderDst e ∈ centeredBox z s → cylinderSrc e ∈ centeredBox z (s+2)) :=
  ⟨fun h => centeredBox_subset_of_mem h (dst_mem_box_one e),
    fun h => centeredBox_subset_add_of_mem h (mem_centeredBox_symm (dst_mem_box_one e))⟩

/-- A reaching arm visits one of the two layers just beyond any square
that stays away from the chart cuts. -/
theorem exists_chartArm_outer_layer (hA : ChartArm z A) (s : ℕ)
    (hw : 4*s+4 ≤ w) (hn : 4*s+4 ≤ n) :
    ∃ y ∈ A, y ∈ centeredBox z (s+2) ∧ y ∉ centeredBox z s := by
  obtain ⟨a,ha,hout⟩ := hA.exists_not_outerFree
  by_contra hmiss
  have inside (y) (hy : y ∈ A) (h : y ∈ centeredBox z (s+2)) : y ∈ centeredBox z s :=
    by_contra fun h' => hmiss ⟨y,hy,h,h'⟩
  have hc : fkColorCompatible cylinderSrc cylinderDst
      (fun e => decide (cylinderSrc e ∈ A ∧ cylinderDst e ∈ A))
      (fun x => decide (x ∈ centeredBox z s)) := by
    intro e he
    obtain ⟨hs,hd⟩ := of_decide_eq_true he
    apply decide_eq_decide.mpr
    exact ⟨fun h => inside _ hd ((centeredBox_neighbor e).1 h),
      fun h => inside _ hs ((centeredBox_neighbor e).2 h)⟩
  have he := fkIntrinsicConnected_color_eq hc (hA.2.2.1 a ha)
  have hz : z ∈ centeredBox z s := by
    simp only [centeredBox,Set.mem_ofPred_eq,sub_self,Fin.val_zero,Nat.zero_le,true_or,and_self]
  exact hout (centeredBox_outer z hw hn (of_decide_eq_true (he.symm.trans (decide_eq_true hz))))

/-- Select any prescribed number of trial centers on the arm within
a deterministic distance of its initial site. -/
theorem exists_chartArm_centers (hA : ChartArm z A) (r m : ℕ)
    (hw : 4*((m+1)*(2*r+6))+4 ≤ w) (hn : 4*((m+1)*(2*r+6))+4 ≤ n) :
    ∃ c : Fin m → CylinderVertex w n,
      (∀ i, c i ∈ A ∧ c i ∈ centeredBox z ((m+1)*(2*r+6))) ∧
      Pairwise fun i j => Disjoint (centeredBox (c i) r) (centeredBox (c j) r) := by
  let d := 2*r+6
  have bound (i : Fin m) : i.val*d+2 ≤ (m+1)*d := by
    have h := Nat.mul_le_mul_right d i.isLt.le
    have hd : 2 ≤ d := by unfold d; omega
    rw [Nat.succ_mul]
    omega
  have step (i : Fin m) : ∃ y ∈ A, y ∈ centeredBox z (i.val*d+2) ∧ y ∉ centeredBox z (i.val*d) := by
    have h : 4*(i.val*d)+4 ≤ 4*((m+1)*d)+4 := by have := bound i; omega
    exact exists_chartArm_outer_layer hA _ (h.trans hw) (h.trans hn)
  choose c hc hi ho using step
  refine ⟨c,fun i => ⟨hc i,centeredBox_mono z (bound i) (hi i)⟩,?_⟩
  have sep (i j : Fin m) (hij : i < j) :
      Disjoint (centeredBox (c i) r) (centeredBox (c j) r) := by
    apply disjoint_centeredBox_of_notMem
    intro h
    apply ho j
    refine centeredBox_mono z ?_ (centeredBox_subset_add_of_mem (hi i) h)
    have hs := Nat.mul_le_mul_right d (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hs
    have hd : 2*r+3 ≤ d := by unfold d; omega
    omega
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (sep i j) (fun h => (sep j i h).symm)

/-- An offset in just the first coordinate suffices for a disjoint copy
of the larger box, even if the transverse period is small. -/
theorem exists_disjoint_centeredBox (z : CylinderVertex w n) (s : ℕ) (hw : 4*s+6 ≤ w) :
    ∃ y ∈ centeredBox z (3*s+10), Disjoint (centeredBox z s) (centeredBox y (s+1)) := by
  let y : CylinderVertex w n := (z.1 + ((2*s+3 : ℕ) : Fin w),z.2)
  have he : (y.1-z.1).val = 2*s+3 := by
    simp only [y,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (show 2*s+3 < w by omega)]
  refine ⟨y,⟨Or.inl (by rw [he]; omega),Or.inl ?_⟩,disjoint_centeredBox_of_notMem ?_⟩
  · simp only [y,sub_self,Fin.val_zero,Nat.zero_le]
  intro h
  have hh := h.1
  rw [he] at hh
  omega

end TFIMCKG.Wire
