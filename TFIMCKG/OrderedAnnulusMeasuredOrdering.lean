module
public import TFIMCKG.OrderedAnnulusMeasuredContacts
public import Mathlib.Data.List.Sort

/-! Canonical finite presentation of all qualifying measured
contacts by their perimeter positions. Equal spatial offsets are
retained: distinct cluster labels can occupy that contact's clock. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L : Type*}

def orderedAnnulusSortedContacts (S : Finset (ℕ × L)) : List (ℕ × L) :=
  S.toList.mergeSort (fun x y => decide (x.1 ≤ y.1))

theorem orderedAnnulusSortedContacts_mem (S : Finset (ℕ × L)) (p : ℕ × L) :
    p ∈ orderedAnnulusSortedContacts S ↔ p ∈ S :=
  (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList

theorem orderedAnnulusSortedContacts_pairwise (S : Finset (ℕ × L)) :
    (orderedAnnulusSortedContacts S).Pairwise (fun x y => x.1 ≤ y.1) := by
  unfold orderedAnnulusSortedContacts
  have h := List.pairwise_mergeSort
    (le:=fun (x y : ℕ × L) => decide (x.1≤y.1))
    (fun a b c ha hb => decide_eq_true (Nat.le_trans (of_decide_eq_true ha) (of_decide_eq_true hb)))
    (fun a b => by rcases Nat.le_total a.1 b.1 with h|h <;> simp [h]) S.toList
  simpa only [decide_eq_true_eq] using h

def orderedAnnulusContactAt (S : Finset (ℕ × L)) (default : ℕ × L) (i : ℕ) : ℕ × L :=
  (orderedAnnulusSortedContacts S).getD i default

theorem orderedAnnulusContactAt_monotone (S : Finset (ℕ × L)) (default : ℕ × L)
    (i k : ℕ) (h : i ≤ k) (hk : k<(orderedAnnulusSortedContacts S).length) :
    (orderedAnnulusContactAt S default i).1 ≤ (orderedAnnulusContactAt S default k).1 := by
  rcases lt_or_eq_of_le h with hh|rfl
  · have hi : i<(orderedAnnulusSortedContacts S).length := hh.trans hk
    unfold orderedAnnulusContactAt
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hk]
    exact (List.pairwise_iff_getElem.mp (orderedAnnulusSortedContacts_pairwise S)) i k hi hk hh
  · exact le_rfl

theorem orderedAnnulusContactAt_surjective (S : Finset (ℕ × L)) (default : ℕ × L)
    (p : ℕ × L) (hp : p ∈ S) :
    ∃ i < (orderedAnnulusSortedContacts S).length, orderedAnnulusContactAt S default i=p := by
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp ((orderedAnnulusSortedContacts_mem S p).mpr hp)
  exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans h⟩

theorem orderedAnnulusMeasured_no_between (S : Finset (ℕ × L)) (default : ℕ × L)
    (i : ℕ) (hi : i+1 < (orderedAnnulusSortedContacts S).length)
    (q : ℕ) (hl : (orderedAnnulusContactAt S default i).1 < q)
    (hr : q < (orderedAnnulusContactAt S default (i+1)).1) :
    ¬ ∃ k, (q,k)∈S := by
  rintro ⟨k,hk⟩
  obtain ⟨t,ht,he⟩ := orderedAnnulusContactAt_surjective S default (q,k) hk
  have hP := congrArg Prod.fst he
  by_cases hs : t ≤ i
  · have h := orderedAnnulusContactAt_monotone S default t i hs (by omega)
    omega
  · have h := orderedAnnulusContactAt_monotone S default (i+1) t (by omega) ht
    omega

end TFIMCKG
