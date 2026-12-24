module
public import TFIMCKG.OrderedAnnulusInitialDeaths
public import TFIMCKG.OrderedAnnulusActiveLabels

/-! Clock-fragment bound for the initial number of active labels.
One label is charged for a column and at most one extra for each
actual closed temporal mesh bond on that column. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedAnnulusSweep_labels_le {L : Type*} [DecidableEq L] (q : ℕ → L) (n : ℕ) :
    ((Finset.range n).image q).card ≤
      1+((Finset.range n).filter fun k => 0<k ∧ q k ≠ q (k-1)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one,Finset.image_insert,Finset.filter_insert]
    by_cases h : 0<n ∧ q n ≠ q (n-1)
    · rw [ite_eq_left h]
      have hNM : n ∉ (Finset.range n).filter (fun k => 0<k ∧ q k ≠ q (k-1)) := by
        intro hM
        exact (Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp hM).1)).elim
      rw [Finset.card_insert_of_notMem hNM]
      have hCard := Finset.card_insert_le (q n) ((Finset.range n).image q)
      omega
    · rw [ite_eq_right h]
      by_cases hn : n=0
      · subst n; simp
      · have he : q n=q (n-1) := by by_contra he; exact h ⟨Nat.pos_of_ne_zero hn,he⟩
        have hM : q n ∈ (Finset.range n).image q := by
          rw [he]
          exact Finset.mem_image.mpr ⟨n-1,Finset.mem_range.mpr (by omega),rfl⟩
        rw [Finset.insert_eq_of_mem hM]
        exact ih

theorem orderedAnnulusClockLabels_le {E V : Type*} {M : ℕ}
    (s d : E → V) (a : GraphFKEdge V E M → Bool) (x : V) :
    let Q := fkClusterSetoid (graphFKSrc s) (graphFKDst d) a
    ((Finset.univ : Finset (Fin (M+1))).image fun t => Quotient.mk Q (x,t)).card ≤
      1+orderedAnnulusClockDeaths M x a := by
  dsimp only
  classical
  let Q := fkClusterSetoid (graphFKSrc s) (graphFKDst d) a
  let label := fun k => Quotient.mk Q (x,Fin.ofNat (M+1) k)
  have hI : ((Finset.range (M+1)).image label) =
      (Finset.univ : Finset (Fin (M+1))).image (fun t => Quotient.mk Q (x,t)) := by
    ext z
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
      have ht : Fin.ofNat (M+1) t.val=t := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt t.isLt
      exact Finset.mem_image.mpr ⟨t.val,Finset.mem_range.mpr t.isLt,by simp [label,ht]⟩
  rw [← hI]
  apply (orderedAnnulusSweep_labels_le label (M+1)).trans
  apply Nat.add_le_add_left
  let D := (Finset.range (M+1)).filter fun k => 0<k ∧ label k ≠ label (k-1)
  let Dead := Finset.univ.filter fun t : Fin (M+1) => a (.inr (x,t))=false
  apply Finset.card_le_card_of_injOn (fun k : ℕ => Fin.ofNat (M+1) (k-1))
    ?_ ?_
  · intro k hk
    obtain ⟨hr,h₀,hn⟩ := Finset.mem_filter.mp hk
    have hK := Finset.mem_range.mp hr
    let t := Fin.ofNat (M+1) (k-1)
    have ht : t+1 = Fin.ofNat (M+1) k := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one']
      change ((k-1)%(M+1)+1%(M+1))%(M+1) = k%(M+1)
      rw [Nat.mod_eq_of_lt (by omega : k-1<M+1),Nat.mod_eq_of_lt (by omega : 1<M+1),
        show k-1+1=k from by omega]
    have hD : a (.inr (x,t))=false := by
      cases he : a (.inr (x,t))
      · rfl
      · exact False.elim (hn (Quotient.sound (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ ⟨.inr (x,t),he,rfl,by exact congrArg (fun s => (x,s)) ht⟩))))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩
  · intro x hx y hy h
    have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hx₀ := (Finset.mem_filter.mp hx).2.1
    have hy₀ := (Finset.mem_filter.mp hy).2.1
    have hh := congrArg Fin.val h
    change (x-1)%(M+1)=(y-1)%(M+1) at hh
    rw [Nat.mod_eq_of_lt (by omega : x-1<M+1),Nat.mod_eq_of_lt (by omega : y-1<M+1)] at hh
    omega

end TFIMCKG
