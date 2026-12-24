module

public import TFIMCKG.NewResults.Radius.Box
import TFIMCKG.NewResults.Wire.Disk
import Mathlib.Data.Finset.Sum

/-!
# Spatial exits from a periodic square

Appendix J.9.3, p. 140, L5389. In each coordinate only two forward
steps can change membership. Counting by their unchanging transverse
coordinate bounds the number of spatial labels available for exit leaves.
-/

public section
namespace TFIMCKG.Wire
open Finset
open scoped Fin.NatCast

variable {w n : ℕ}

/-- At radius zero the incoming step starts one site before the center.
For a nonzero radius it starts at offset minus the radius. -/
private theorem axis_changes [NeZero n] (a : Fin n) (R : ℕ) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ x,
      ¬ (((x-a).val ≤ R ∨ n < (x-a).val + R) ↔
        ((finRotate n x-a).val ≤ R ∨ n < (finRotate n x-a).val + R)) → x ∈ S := by
  let A : Finset ℕ := {R,n - max 1 R}
  refine ⟨A.image (fun k : ℕ => (k : Fin n) + a),card_image_le.trans card_le_two,?_⟩
  intro x h
  refine mem_image.mpr ⟨(x-a).val,?_,by rw [Fin.cast_val_eq_self,sub_add_cancel]⟩
  rw [finRotate_apply,add_sub_right_comm,← finRotate_apply,finRotate_val_eq_mod] at h
  simp only [A,mem_insert,mem_singleton]
  by_cases hx : (x-a).val+1 < n
  · rw [Nat.mod_eq_of_lt hx] at h
    omega
  rw [show (x-a).val+1 = n by omega,Nat.mod_self] at h
  omega

variable [NeZero w] [NeZero n]

/-- All labels with exactly one endpoint in the box lie on two rows or
two columns. This includes edges entering the box across a periodic seam. -/
theorem exists_centeredBox_rim (z : CylinderVertex w n) (R : ℕ) :
    ∃ S : Finset (CylinderEdge w n), S.card ≤ 32*(R+1) ∧
      ∀ e, ¬ (cylinderSrc e ∈ centeredBox z R ↔ cylinderDst e ∈ centeredBox z R) → e ∈ S := by
  obtain ⟨X,hX,hx⟩ := axis_cover R z.1
  obtain ⟨Y,hY,hy⟩ := axis_cover R z.2
  obtain ⟨A,hA,ha⟩ := axis_changes z.1 R
  obtain ⟨B,hB,hb⟩ := axis_changes z.2 R
  refine ⟨(A ×ˢ Y).disjSum (X ×ˢ B),?_,?_⟩
  · rw [card_disjSum,card_product,card_product]
    exact (Nat.add_le_add (Nat.mul_le_mul hA hY) (Nat.mul_le_mul hX hB)).trans (by omega)
  rintro (⟨x,y⟩ | ⟨x,y⟩) h
  · simp only [cylinderSrc,cylinderDst,Sum.elim_inl,id_eq,centeredBox,Set.mem_ofPred_eq] at h
    refine inl_mem_disjSum.mpr (mem_product.mpr ⟨ha x ?_,hy y ?_⟩)
    · exact fun he => h (and_congr_left' he)
    by_contra he
    exact h (by simp only [he,and_false])
  simp only [cylinderSrc,cylinderDst,Sum.elim_inr,id_eq,centeredBox,Set.mem_ofPred_eq] at h
  refine inr_mem_disjSum.mpr (mem_product.mpr ⟨hx x ?_,hb y ?_⟩)
  · by_contra he
    exact h (by simp only [he,false_and])
  exact fun he => h (and_congr_right' he)

end TFIMCKG.Wire
