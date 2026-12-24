module

public import TFIMCKG.NewResults.Contacts.Graph

/-!
# Vertices of a pair of skeletons

Appendix J.3.1, L4961–4975. A mask appearing in both copies counts
twice. Visitor counts are measured at the inverse shift in the second
copy and at the actual position in the first.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {w h M : ℕ} (t : SkeletonPair w h M)

abbrev ListedVertex := (↥t.1) ⊕ (↥t.2)

abbrev NamedShape (w h M : ℕ) := CylinderShape w h M ⊕ CylinderShape w h M

def listedName : ListedVertex t → NamedShape w h M :=
  Sum.map Subtype.val Subtype.val

def listedColor : ListedVertex t → Bool := Sum.elim (fun _ => false) (fun _ => true)

def listedShape : ListedVertex t → CylinderShape w h M := Sum.elim Subtype.val Subtype.val

theorem listedName_mem (v : ListedVertex t) :
    listedName t v ∈ t.1.disjSum t.2 := by
  cases v <;> simp [listedName]

theorem listed_card : Fintype.card (ListedVertex t) = t.1.card + t.2.card := by
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]

private theorem count_filter {X : Type} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem listed_color_card (b : Bool) :
    (univ.filter fun v => listedColor t v = b).card = (if b then t.2.card else t.1.card) := by
  rw [count_filter,Fintype.sum_sum_type]
  cases b <;> simp [listedColor]

theorem listed_charged [NeZero w] [NeZero h] {K g : ℝ}
    (hp : iidMass (transverseSkeleton K g M w h) t ≠ 0) (v : ListedVertex t) :
    ChargedTrace (listedShape t v) := by
  cases v with
  | inl x => exact chargedTrace_of_skeleton (left_ne_zero_of_mul hp) x.property
  | inr x => exact chargedTrace_of_skeleton (right_ne_zero_of_mul hp) x.property

variable [NeZero w] (z : Bool × Fin w)

abbrev listedAt := movedTrace (listedColor t) (listedShape t) z

theorem listed_visitors (x : CylinderVertex w h) :
    (univ.filter fun v => visitsRod x (listedAt t z v)).card =
      rodVisitors x t.1 + rodVisitors ((shiftRod z).symm x) t.2 := by
  have hv (P : CylinderShape w h M) :
      visitsRod x (shiftShape z h M P) ↔ visitsRod ((shiftRod z).symm x) P := by
    simpa using visitsRod_shiftShape z ((shiftRod z).symm x) P
  rw [count_filter,Fintype.sum_sum_type]
  simp only [count_filter,listedAt,movedTrace,
    listedColor,listedShape,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,
    ↓reduceIte,hv,rodVisitors]
  rw [← sum_coe_sort (s := t.1), ← sum_coe_sort (s := t.2)]

theorem listed_hub_contact [NeZero h] {K g : ℝ}
    (hp : iidMass (transverseSkeleton K g M w h) t ≠ 0)
    {v u : ListedVertex t} (hr : crossHub (listedColor t) (listedShape t) z v u)
    (a : ListedVertex t) :
    traceContact (listedAt t z v) (listedAt t z a) ∨
    traceContact (listedAt t z u) (listedAt t z a) := by
  obtain ⟨b,c,hw,hc⟩ := (listed_charged t hp a).vertical
  have ha : ∃ d, traceDisplacement (listedAt t z a) d c := by
    unfold listedAt movedTrace
    split
    · exact ⟨_,hw.shift z⟩
    exact ⟨_,hw⟩
  obtain ⟨d,hd⟩ := ha
  exact hr.2.touches hd hc

end TFIMCKG
