module

public import TFIMCKG.NewResults.Erasure.Box

/-! Geometry of the conditional queries in Appendix L.2.5–6, pp. 159–160,
L5849–5862. Both the children and the exterior addresses depend only on
locations. The bounds hold on clipped squares and on tori. -/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L t w : ℕ}

@[simp] theorem rodBoxDistance_self (b : Boundary) (i : Site L) :
    rodBoxDistance b i i = 0 := by
  simp only [rodBoxDistance, disorderedCoordinateDistance_self, max_self]

theorem rodBoxDistance_comm (b : Boundary) (i j : Site L) :
    rodBoxDistance b i j = rodBoxDistance b j i := by
  unfold rodBoxDistance
  rw [disorderedCoordinateDistance_comm b i.1 j.1, disorderedCoordinateDistance_comm b i.2 j.2]

theorem rodBoxDistance_triangle (b : Boundary) (i j k : Site L) :
    rodBoxDistance b i k ≤ rodBoxDistance b i j + rodBoxDistance b j k := by
  unfold rodBoxDistance
  exact max_le
    ((disorderedCoordinateDistance_triangle b i.1 j.1 k.1).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((disorderedCoordinateDistance_triangle b i.2 j.2 k.2).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Unpinned interior rods on the boundary of the local ball. -/
def queryChildren (b : Boundary) (t : ℕ) (S : Finset (Site L)) (P : Finset ↥S) (i : ↥S) :
    Finset ↥S :=
  S.attach.filter fun j => j ∉ P ∧ rodBoxDistance b i.val j.val = t

/-- Exterior rods whose fields may be needed anywhere in the local ball. -/
def queryContacts (b : Boundary) (t : ℕ) (B : Finset (Site L)) (i : Site L) :
    Finset ↥B :=
  B.attach.filter fun j => rodBoxDistance b i j ≤ t

/-- A common size bound for the children and the exterior addresses of a call. -/
def queryDegree (t : ℕ) : ℕ := (2 * (t + 1)) ^ 2

@[simp] theorem mem_queryChildren {b : Boundary} {S : Finset (Site L)} {P : Finset ↥S}
    {i j : ↥S} :
    j ∈ queryChildren b t S P i ↔ j ∉ P ∧ rodBoxDistance b i.val j.val = t := by
  simp only [queryChildren, Finset.mem_filter, Finset.mem_attach, true_and]

@[simp] theorem mem_queryContacts {b : Boundary} {B : Finset (Site L)}
    {i : Site L} {j : ↥B} :
    j ∈ queryContacts b t B i ↔ rodBoxDistance b i j ≤ t := by
  simp only [queryContacts, Finset.mem_filter, Finset.mem_attach, true_and]

theorem disjoint_queryChildren (b : Boundary) (t : ℕ) (S : Finset (Site L))
    (P : Finset ↥S) (i : ↥S) : Disjoint P (queryChildren b t S P i) :=
  Finset.disjoint_right.mpr fun _ hj => (mem_queryChildren.mp hj).1

theorem self_notMem_queryChildren (b : Boundary) (ht : 1 ≤ t) (S : Finset (Site L))
    (P : Finset ↥S) (i : ↥S) : i ∉ queryChildren b t S P i := by
  intro hi
  have h := (mem_queryChildren.mp hi).2
  rw [rodBoxDistance_self] at h
  exact (Nat.ne_of_lt ht) h

theorem one_le_queryDegree (t : ℕ) : 1 ≤ queryDegree t :=
  Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos t))

theorem card_queryContacts_le (b : Boundary) (t : ℕ) (B : Finset (Site L)) (i : Site L) :
    (queryContacts b t B i).card ≤ queryDegree t := by
  refine le_trans ?_ (card_rodBoxInterior_le b i (t + 1))
  refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro j hj
  exact mem_rodBoxInterior.mpr (Nat.lt_succ_of_le (mem_queryContacts.mp hj))

theorem card_queryChildren_le (b : Boundary) (t : ℕ) (S : Finset (Site L))
    (P : Finset ↥S) (i : ↥S) : (queryChildren b t S P i).card ≤ queryDegree t := by
  refine (Finset.card_le_card ?_).trans (card_queryContacts_le b t S i)
  intro j hj
  exact mem_queryContacts.mpr (mem_queryChildren.mp hj).2.le

/-- A recursive call can reduce the remaining radial distance by at most one radius. -/
theorem queryChildren_shift (b : Boundary) (t : ℕ) (S : Finset (Site L))
    (P : Finset ↥S) (i : ↥S) (o : Site L) (r : ℕ) :
    ∀ j ∈ queryChildren b t S P i,
      r - rodBoxDistance b o i ≤ r - rodBoxDistance b o j + t := by
  intro j hj
  have h := rodBoxDistance_triangle b o i j
  rw [(mem_queryChildren.mp hj).2] at h
  omega

/-- A call inspecting an outer address must already be within one radius of the ring. -/
theorem sub_rodBoxDistance_le_of_queryContacts (b : Boundary) (t : ℕ) (i o : Site L) (r : ℕ) :
    0 < (queryContacts b t (rodBoxRing b o r) i).card → r - rodBoxDistance b o i ≤ t := by
  intro h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h
  have hdist := rodBoxDistance_triangle b o i j
  rw [mem_rodBoxRing.mp j.property] at hdist
  exact (Nat.sub_le_iff_le_add'.mpr hdist).trans (mem_queryContacts.mp hj)

theorem rodBoxRing_subset_rodBoxInterior (b : Boundary) (o : Site L) (j : ℕ) (hw : 0 < w) :
    rodBoxRing b o j ⊆ rodBoxInterior b o (j + w) := by
  intro i hi
  rw [mem_rodBoxInterior, mem_rodBoxRing.mp hi]
  exact Nat.lt_add_of_pos_right hw

end TFIMCKG
