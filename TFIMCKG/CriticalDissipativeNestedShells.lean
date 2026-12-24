module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Abel

/-! Intersecting-shell Duhamel arguments are legitimate only because
the discarded *disjoint* shells telescope to an honest generator at
each center. This finite prefix statement does not presume contractivity
of any signed shell difference. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V C A : Type*} [AddCommGroup A]

theorem criticalDisjointNestedShells_prefix (Z : ℕ→Finset V) (hZ : Monotone Z)
    (X : Finset V) (N : ℕ) :
    ∃ m≤N,(Finset.range N).filter (fun r=>Disjoint X (Z r))=Finset.range m := by
  by_cases h : ∃ r : ℕ,r<N ∧ ¬Disjoint X (Z r)
  · let m := Nat.find h
    have hm : m<N ∧ ¬Disjoint X (Z m) := Nat.find_spec h
    refine ⟨m,hm.1.le,?_⟩
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hr,hD⟩
      by_contra hlt
      apply hm.2
      exact Finset.disjoint_left.mpr fun _ hx hz=> (Finset.disjoint_left.mp hD) hx (hZ (le_of_not_gt hlt) hz)
    · intro hr
      refine ⟨hr.trans hm.1,?_⟩
      by_contra hn
      exact (not_le_of_gt hr) (Nat.find_min' h ⟨hr.trans hm.1,hn⟩)
  · refine ⟨N,le_rfl,?_⟩
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.left,fun hr=>⟨hr,by
      by_contra hn
      exact h ⟨r,hr,hn⟩⟩⟩

theorem criticalDisjointNestedShells_telescope (Z : ℕ→Finset V)
    (hZ : Monotone Z) (X : Finset V) (N : ℕ) (D : ℕ→A) (h₀ : D 0=0) :
    ∃ m≤N, (∑ r∈(Finset.range N).filter (fun r=>Disjoint X (Z r)),(D (r+1)-D r))=D m := by
  obtain ⟨m,hm,he⟩ := criticalDisjointNestedShells_prefix Z hZ X N
  refine ⟨m,hm,?_⟩
  have hs (n : ℕ) : (∑ r∈Finset.range n,(D (r+1)-D r))=D n-D 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; abel
  rw [he,hs m,h₀,sub_zero]

/-- Any fixed active-center subset may be used; at each center pick its
largest retained genuine truncation (zero for the empty prefix). -/
theorem criticalDisjointNestedShells_telescope_centers
    (S : Finset C) (Z : C→ℕ→Finset V) (hZ : ∀ c,Monotone (Z c))
    (X : Finset V) (N : C→ℕ) (D : C→ℕ→A) (h₀ : ∀ c,D c 0=0) :
    ∃ m : C→ℕ,(∀ c,m c≤N c) ∧
      (∑ c∈S,∑ r∈(Finset.range (N c)).filter (fun r=>Disjoint X (Z c r)),
        (D c (r+1)-D c r))=∑ c∈S,D c (m c) := by
  have h (c : C) := criticalDisjointNestedShells_telescope (Z c) (hZ c) X (N c) (D c) (h₀ c)
  let m (c : C) := Classical.choose (h c)
  have hm (c : C) := Classical.choose_spec (h c)
  refine ⟨m,fun c=>(hm c).1,?_⟩
  exact Finset.sum_congr rfl (fun c _=>(hm c).2)

end TFIMCKG
