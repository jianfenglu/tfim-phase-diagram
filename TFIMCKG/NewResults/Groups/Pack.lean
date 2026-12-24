module

public import TFIMCKG.NewResults.Groups.Trials
public import Mathlib.Data.Fintype.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Rod trials for disjoint groups of vertices

Appendix J.3.3, pp. 124–125, L5017, applied in J.3.4–5, L5028–5042.
For a given rod, each group using it supplies a visiting vertex. Disjoint
groups cannot supply the same visitor. The two contacts of one group
may have different witnesses, and their rods may coincide.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {I V R : Type*} [Fintype V] {s : Finset I} {A : I → Finset R}
  {B : I → Finset V} {visit : V → R → Prop} {d : ℕ} {Δ : ℝ}

/-- Count trials using a given rod by the vertices visiting that rod. -/
theorem card_rod_trials_le_of_disjoint_groups (hd : (s : Set I).PairwiseDisjoint B)
    (hinc : ∀ i ∈ s, ∀ r ∈ A i, ∃ v ∈ B i, visit v r) (r : R) :
    (s.filter fun i => r ∈ A i).card ≤ (univ.filter fun v => visit v r).card := by
  refine card_le_card_of_forall_subsingleton (fun i v => v ∈ B i) ?_ ?_
  · intro i hi
    obtain ⟨his, hr⟩ := mem_filter.mp hi
    obtain ⟨v, hv, hv'⟩ := hinc i his r hr
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv'⟩, hv⟩
  intro v _ i hi j hj
  exact pairwiseDisjoint_iff.mp hd (mem_filter.mp hi.1).1 (mem_filter.mp hj.1).1
    ⟨v, mem_inter.mpr ⟨hi.2, hj.2⟩⟩

/-- A visitor bound on used rods suffices for packing the trials indexed
by disjoint groups. No bound on group size is needed. -/
theorem exists_disjoint_rod_trials_of_groups
    (hne : ∀ i ∈ s, (A i).Nonempty) (hsize : ∀ i ∈ s, (A i).card ≤ d)
    (hd : (s : Set I).PairwiseDisjoint B)
    (hinc : ∀ i ∈ s, ∀ r ∈ A i, ∃ v ∈ B i, visit v r)
    (hload : ∀ r ∈ s.biUnion A, ((univ.filter fun v => visit v r).card : ℝ) ≤ Δ) :
    ∃ t ⊆ s, (t : Set I).PairwiseDisjoint A ∧ (s.card : ℝ) ≤ t.card * (d : ℝ) * Δ := by
  refine exists_disjoint_rod_trials hne hsize fun r hr => ?_
  exact (Nat.cast_le.mpr (card_rod_trials_le_of_disjoint_groups hd hinc r)).trans (hload r hr)

/-- Trials indexed by individual vertices, as for retained common neighbors. -/
theorem exists_disjoint_rod_trials_of_visits {s : Finset V} {A : V → Finset R}
    (hne : ∀ i ∈ s, (A i).Nonempty) (hsize : ∀ i ∈ s, (A i).card ≤ d)
    (hinc : ∀ i ∈ s, ∀ r ∈ A i, visit i r)
    (hload : ∀ r ∈ s.biUnion A, ((univ.filter fun v => visit v r).card : ℝ) ≤ Δ) :
    ∃ t ⊆ s, (t : Set V).PairwiseDisjoint A ∧ (s.card : ℝ) ≤ t.card * (d : ℝ) * Δ := by
  refine exists_disjoint_rod_trials_of_groups (B := fun v => {v}) hne hsize ?_ ?_ hload
  · exact fun _ _ _ _ h => disjoint_singleton.mpr h
  exact fun i hi r hr => ⟨i, mem_singleton_self i, hinc i hi r hr⟩

/-- For direct attachments, pick a subfamily with distinct chosen rods. -/
theorem exists_distinct_direct_rods {a : I → R}
    (hd : (s : Set I).PairwiseDisjoint B)
    (hinc : ∀ i ∈ s, ∃ v ∈ B i, visit v (a i))
    (hload : ∀ i ∈ s, ((univ.filter fun v => visit v (a i)).card : ℝ) ≤ Δ) :
    ∃ t ⊆ s, (t : Set I).InjOn a ∧ (s.card : ℝ) ≤ t.card * Δ := by
  obtain ⟨t, ht, ht', hcard⟩ := exists_disjoint_rod_trials_of_groups
    (A := fun i => {a i}) (d := 1) (visit := visit) (Δ := Δ)
    (fun i _ => singleton_nonempty _) (fun i _ => (card_singleton _).le) hd
    (fun i hi r hr => by rw [mem_singleton.mp hr]; exact hinc i hi)
    (fun r hr => by
      obtain ⟨i, hi, hr⟩ := mem_biUnion.mp hr
      rw [mem_singleton.mp hr]
      exact hload i hi)
  refine ⟨t, ht, ?_, by simpa only [Nat.cast_one, mul_one] using hcard⟩
  exact fun _ hi _ hj heq => by_contra fun h => (disjoint_singleton.mp (ht' hi hj h)) heq

/-- A two-step connection uses at most two rods per intermediary. This gives
the greedy factor `2 * Δ` before the extra slack in J.3.3. -/
theorem exists_disjoint_two_step_rod_trials {a b : I → R}
    (hd : (s : Set I).PairwiseDisjoint B)
    (hinc : ∀ i ∈ s, (∃ v ∈ B i, visit v (a i)) ∧ ∃ v ∈ B i, visit v (b i))
    (hload : ∀ i ∈ s, ((univ.filter fun v => visit v (a i)).card : ℝ) ≤ Δ ∧
      ((univ.filter fun v => visit v (b i)).card : ℝ) ≤ Δ) :
    ∃ t ⊆ s, (t : Set I).PairwiseDisjoint (fun i => ({a i, b i} : Finset R)) ∧
      (s.card : ℝ) ≤ t.card * (2 : ℝ) * Δ := by
  have hsize (i : I) (_ : i ∈ s) : ({a i, b i} : Finset R).card ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2)]
  refine exists_disjoint_rod_trials_of_groups (visit := visit)
    (fun i _ => insert_nonempty _ _) hsize hd ?_ ?_
  · intro i hi r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (hinc i hi).1
    · exact (hinc i hi).2
  intro r hr
  obtain ⟨i, hi, hr⟩ := mem_biUnion.mp hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact (hload i hi).1
  · exact (hload i hi).2

end TFIMCKG
