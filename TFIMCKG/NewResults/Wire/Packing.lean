module

public import TFIMCKG.NewResults.Radius.Box

/-!
# Packing encounter boxes on a periodic cylinder

Appendix J.9.3, p. 140, L5389–5391. A regular grid of disjoint boxes
fits into one square of radius linear in the number of rows. The
separation test applies also to centers chosen along a ray.
-/

public section
namespace TFIMCKG.Wire
open scoped Fin.NatCast

variable {w n r s m : ℕ}

private theorem offset_add {x y : Fin n}
    (hx : x.val ≤ r ∨ n < x.val + r) (hy : y.val ≤ s ∨ n < y.val + s) :
    (x + y).val ≤ r+s ∨ n < (x + y).val + (r+s) := by
  rw [Fin.val_add_eq_ite]
  split <;> omega

private theorem offset_sub {x y : Fin n}
    (hx : x.val ≤ r ∨ n < x.val + r) (hy : y.val ≤ s ∨ n < y.val + s) :
    (x - y).val ≤ r+s+1 ∨ n < (x - y).val + (r+s+1) := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite x y
  split at h <;> omega

variable [NeZero w] [NeZero n] {z c : CylinderVertex w n}

/-- Adding the offsets of nested boxes adds their radii. -/
theorem centeredBox_subset_add_of_mem (h : c ∈ centeredBox z r) :
    centeredBox c s ⊆ centeredBox z (r+s) := by
  intro x hx
  rw [Nat.add_comm]
  have h₁ := offset_add hx.1 h.1
  have h₂ := offset_add hx.2 h.2
  rw [sub_add_sub_cancel] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem centeredBox_subset_of_mem (h : c ∈ centeredBox z r) :
    centeredBox c s ⊆ centeredBox z (r+s+1) :=
  (centeredBox_subset_add_of_mem h).trans (centeredBox_mono z (Nat.le_succ _))

/-- The extra unit accounts for the asymmetric interval of offsets. -/
theorem mem_centeredBox_of_common_point {x : CylinderVertex w n}
    (hx : x ∈ centeredBox z r) (hy : x ∈ centeredBox c s) :
    c ∈ centeredBox z (r+s+1) := by
  have h₁ := offset_sub hx.1 hy.1
  have h₂ := offset_sub hx.2 hy.2
  rw [sub_sub_sub_cancel_left] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem mem_centeredBox_symm (h : c ∈ centeredBox z r) :
    z ∈ centeredBox c (r+1) := by
  have hc : c ∈ centeredBox c 0 := by
    simp only [centeredBox,Set.mem_ofPred_eq,sub_self,Fin.val_zero,le_refl,true_or,and_self]
  simpa only [zero_add] using mem_centeredBox_of_common_point hc h

/-- Centers far apart in either coordinate give disjoint trial boxes. -/
theorem disjoint_centeredBox_of_notMem (h : c ∉ centeredBox z (r+s+1)) :
    Disjoint (centeredBox z r) (centeredBox c s) :=
  Set.disjoint_left.mpr fun _ hx hy => h (mem_centeredBox_of_common_point hx hy)

private theorem grid_index_eq {d : ℕ} (hn : (m+1)*d ≤ n)
    (i j : Fin m) (a : Fin n)
    (h : ((a + ((j.val*d : ℕ) : Fin n)) - (a + ((i.val*d : ℕ) : Fin n))).val ≤ d-1 ∨
      n < ((a + ((j.val*d : ℕ) : Fin n)) - (a + ((i.val*d : ℕ) : Fin n))).val + (d-1))
    (hd : 0 < d) : i = j := by
  rw [add_sub_add_left_eq_sub] at h
  have hi := Nat.mul_le_mul_right d i.isLt.le
  have hj := Nat.mul_le_mul_right d j.isLt.le
  rw [Nat.succ_mul] at hn
  have hv := Fin.intCast_val_sub_eq_sub_add_ite
    ((j.val*d : ℕ) : Fin n) ((i.val*d : ℕ) : Fin n)
  rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (show j.val*d < n by omega),
    Nat.mod_eq_of_lt (show i.val*d < n by omega)] at hv
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hij|hij|hij
  · have hk := Nat.mul_le_mul_right d hij
    rw [Nat.succ_mul] at hk
    split at hv <;> omega
  · exact hij
  have hk := Nat.mul_le_mul_right d hij
  rw [Nat.succ_mul] at hk
  split at hv <;> omega

/-- A square of radius linear in the grid side contains all the trial
boxes and is itself visible within a common radius of every trial. -/
theorem exists_centeredBox_packing (z : CylinderVertex w n) (r m : ℕ)
    (hw : (m+1)*(2*r+4) ≤ w) (hn : (m+1)*(2*r+4) ≤ n) :
    ∃ c : Fin m × Fin m → CylinderVertex w n,
      (Pairwise fun i j => Disjoint (centeredBox (c i) r) (centeredBox (c j) r)) ∧
      (∀ i, centeredBox (c i) r ⊆ centeredBox z ((m+1)*(2*r+4))) ∧
      (∀ i, centeredBox z ((m+1)*(2*r+4)) ⊆ centeredBox (c i) (4*((m+1)*(2*r+4))+4)) := by
  let d := 2*r+4
  let c (i : Fin m × Fin m) : CylinderVertex w n :=
    (z.1 + ((i.1.val*d : ℕ) : Fin w),z.2 + ((i.2.val*d : ℕ) : Fin n))
  have hd : 0 < d := by unfold d; omega
  have hc (i) : c i ∈ centeredBox z (m*d) := by
    refine ⟨Or.inl ?_,Or.inl ?_⟩
    · simp only [c,add_sub_cancel_left,Fin.val_natCast]
      exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right d i.1.isLt.le)
    simp only [c,add_sub_cancel_left,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_right d i.2.isLt.le)
  refine ⟨c,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_centeredBox_of_notMem
    intro h
    have h' := centeredBox_mono (c i) (show r+r+1 ≤ d-1 by unfold d; omega) h
    exact hij (Prod.ext (grid_index_eq hw i.1 j.1 z.1 h'.1 hd)
      (grid_index_eq hn i.2 j.2 z.2 h'.2 hd))
  · intro i
    refine (centeredBox_subset_add_of_mem (s := r) (hc i)).trans (centeredBox_mono z ?_)
    change m*d+r ≤ (m+1)*d
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (show r ≤ d by unfold d; omega) _
  intro i
  refine (centeredBox_subset_add_of_mem (s := (m+1)*d)
    (mem_centeredBox_symm (hc i))).trans (centeredBox_mono (c i) ?_)
  change m*d+1+(m+1)*d ≤ 4*((m+1)*d)+4
  rw [Nat.succ_mul]
  omega

end TFIMCKG.Wire
