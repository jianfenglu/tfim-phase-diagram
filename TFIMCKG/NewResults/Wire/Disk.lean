module

public import TFIMCKG.NewResults.Radius.Box
import Mathlib.Data.Finset.Sum

/-!
# Internal bonds of a periodic box

Appendix J.9.2, pp. 139–140, L5379–5381. Use the face-centered box
of the annulus construction, retaining both forward edge labels even
when a side has period two. The bounds and paths allow the offsets
to wrap around the torus.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Wire
open Finset
open scoped Classical Fin.NatCast

variable {w n : ℕ} (z : CylinderVertex w n) (r : ℕ)

/-- The finite site set of the face-centered box. -/
def disk : Finset (CylinderVertex w n) := (centeredBox z r).toFinset

@[simp] theorem mem_disk (x : CylinderVertex w n) : x ∈ disk z r ↔ x ∈ centeredBox z r :=
  Set.mem_toFinset

/-- Spatial labels whose two ends both lie in the box. -/
def ties : Finset (CylinderEdge w n) :=
  univ.filter fun e => cylinderSrc e ∈ disk z r ∧ cylinderDst e ∈ disk z r

@[simp] theorem mem_ties (e : CylinderEdge w n) :
    e ∈ ties z r ↔ cylinderSrc e ∈ disk z r ∧ cylinderDst e ∈ disk z r := by
  simp only [ties, mem_filter, mem_univ, true_and]

private theorem ne_rotate {m : ℕ} (hm : 2 ≤ m) (a : Fin m) : a ≠ finRotate m a := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq_mod] at hv
  by_cases ha : a.val + 1 < m
  · rw [Nat.mod_eq_of_lt ha] at hv
    omega
  rw [show a.val + 1 = m by omega, Nat.mod_self] at hv
  omega

theorem ties_ne (hw : 2 ≤ w) (hn : 2 ≤ n) (e : CylinderEdge w n) (_he : e ∈ ties z r) :
    cylinderSrc e ≠ cylinderDst e := by
  rcases e with ⟨a,b⟩ | ⟨a,b⟩
  · exact fun h => ne_rotate hw a (congrArg Prod.fst h)
  exact fun h => ne_rotate hn b (congrArg Prod.snd h)

theorem ties_coupling (K : ℝ) (e : CylinderEdge w n) (_he : e ∈ ties z r) :
    cylinderCoupling K K K e = K := by
  rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [cylinderCoupling, axialCoupling]

section Axis
variable {m : ℕ} [NeZero m] (c x : Fin m)

private theorem offset_cases (hx : (x-c).val ≤ r ∨ m < (x-c).val + r) :
    (∃ k : ℕ, k ≤ r ∧ c + (k : Fin m) = x) ∨ (∃ k : ℕ, k < r ∧ c - (k : Fin m) = x) := by
  rcases hx with h | h
  · exact Or.inl ⟨(x-c).val, h, by rw [Fin.cast_val_eq_self, add_sub_cancel]⟩
  refine Or.inr ⟨(c-x).val, ?_, by rw [Fin.cast_val_eq_self, sub_sub_cancel]⟩
  rw [← neg_sub x c, Fin.val_neg]
  split <;> omega

theorem axis_cover :
    ∃ S : Finset (Fin m), S.card ≤ 2*r+1 ∧
      ∀ a, (a-c).val ≤ r ∨ m < (a-c).val + r → a ∈ S := by
  let A := (range (r+1)).image (fun k : ℕ => c + (k : Fin m))
  let B := (range r).image (fun k : ℕ => c - (k : Fin m))
  refine ⟨A ∪ B, ?_, fun a ha => ?_⟩
  · refine (card_union_le A B).trans ?_
    have hA : A.card ≤ r+1 := card_image_le.trans_eq (card_range _)
    have hB : B.card ≤ r := card_image_le.trans_eq (card_range _)
    omega
  rcases offset_cases r c a ha with ⟨k,hk,he⟩ | ⟨k,hk,he⟩
  · exact mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), he⟩)
  exact mem_union_right _ (mem_image.mpr ⟨k, mem_range.mpr hk, he⟩)

private theorem axis_eq {α : Type} (F : Fin m → α)
    (hstep : ∀ a b, finRotate m a = b →
      ((a-c).val ≤ r ∨ m < (a-c).val + r) →
      ((b-c).val ≤ r ∨ m < (b-c).val + r) → F a = F b)
    (hx : (x-c).val ≤ r ∨ m < (x-c).val + r) : F c = F x := by
  have hpos (k : ℕ) (hk : k ≤ r) : (c + (k : Fin m) - c).val ≤ r := by
    rw [add_sub_cancel_left, Fin.val_natCast]
    exact (Nat.mod_le _ _).trans hk
  have hneg (k : ℕ) (hk : k < r) :
      (c - (k : Fin m) - c).val ≤ r ∨ m < (c - (k : Fin m) - c).val + r := by
    rw [sub_sub_cancel_left, Fin.val_neg]
    have hk' : (k : Fin m).val ≤ k := by rw [Fin.val_natCast]; exact Nat.mod_le _ _
    split <;> omega
  rcases offset_cases r c x hx with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · clear hx
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := Nat.le_of_succ_le hk
      exact (ih hl).trans (hstep _ _ (by rw [finRotate_apply, Nat.cast_succ, add_assoc])
        (.inl (hpos k hl)) (.inl (hpos _ hk)))
  clear hx
  induction k with
  | zero => simp
  | succ k ih =>
    have hl := Nat.lt_of_succ_lt hk
    exact (ih hl).trans (hstep _ _
      (by rw [finRotate_apply, Nat.cast_succ, ← sub_sub, sub_add_cancel])
      (hneg _ hk) (hneg k hl)).symm

end Axis

variable [NeZero w] [NeZero n]

theorem card_disk_le : (disk z r).card ≤ (2*r+1)^2 := by
  obtain ⟨A,hA,ha⟩ := axis_cover r z.1
  obtain ⟨B,hB,hb⟩ := axis_cover r z.2
  have hsub : disk z r ⊆ A ×ˢ B := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := (mem_disk z r x).mp hx
    exact mem_product.mpr ⟨ha _ h₁, hb _ h₂⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul hA hB

theorem card_ties_le : (ties z r).card ≤ 2 * (2*r+1)^2 := by
  have hsub : ties z r ⊆ (disk z r).disjSum (disk z r) := by
    intro e he
    have h := ((mem_ties z r e).mp he).1
    cases e
    · exact inl_mem_disjSum.mpr h
    exact inr_mem_disjSum.mpr h
  refine (card_le_card hsub).trans ?_
  rw [card_disjSum, ← two_mul]
  exact Nat.mul_le_mul_left _ (card_disk_le z r)

/-- Every pair of sites is connected using only internal spatial labels. -/
theorem ties_connected (x y : CylinderVertex w n) (hx : x ∈ disk z r) (hy : y ∈ disk z r) :
    fkIntrinsicConnected cylinderSrc cylinderDst (fun e => decide (e ∈ ties z r)) x y := by
  let Q := fun e => decide (e ∈ ties z r)
  let C := oddPart cylinderSrc cylinderDst Q
  have step (e : CylinderEdge w n) (ha : cylinderSrc e ∈ centeredBox z r)
      (hb : cylinderDst e ∈ centeredBox z r) : C (cylinderSrc e) = C (cylinderDst e) :=
    oddPart_edge cylinderSrc cylinderDst Q (e := e)
      (decide_eq_true ((mem_ties z r e).mpr
        ⟨(mem_disk z r _).mpr ha, (mem_disk z r _).mpr hb⟩))
  have fromCenter (v : CylinderVertex w n) (hv : v ∈ disk z r) : C z = C v := by
    obtain ⟨h₁,h₂⟩ := (mem_disk z r v).mp hv
    have hz : (z.2 - z.2).val ≤ r := by simp
    trans C (v.1,z.2)
    · refine axis_eq r z.1 v.1 (fun a => C (a,z.2)) ?_ h₁
      rintro a b rfl ha hb
      exact step (.inl (a,z.2)) ⟨ha,.inl hz⟩ ⟨hb,.inl hz⟩
    refine axis_eq r z.2 v.2 (fun b => C (v.1,b)) ?_ h₂
    rintro a b rfl ha hb
    exact step (.inr (v.1,a)) ⟨h₁,ha⟩ ⟨h₁,hb⟩
  exact Quotient.exact ((fromCenter x hx).symm.trans (fromCenter y hy))

end TFIMCKG.Wire
