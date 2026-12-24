module

public import TFIMCKG.NewResults.Skeleton.Factors
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Inverting fair thinning of a finite set

Appendix J.2.1, p. 119, L4866–4879. The inversion works on arbitrary
observables of the whole retained family. In particular it keeps the
edge sets of the retained components.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {X : Type}

/-- Mean over all subsets, with each element independently retained with probability 1/2. -/
def fairSubsets (f : Finset X → ℝ) (C : Finset X) :=
  (∑ T ∈ C.powerset, f T) / 2 ^ C.card

variable [DecidableEq X]

/-- Inverse of the average over subsets. -/
def undoThinning (f : Finset X → ℝ) (C : Finset X) :=
  ∑ F ∈ C.powerset, (-1 : ℝ) ^ (C \ F).card * (2 ^ F.card * f F)

omit [DecidableEq X] in
theorem fairSubsets_one (C : Finset X) : fairSubsets (fun _ => 1) C = 1 := by
  simp [fairSubsets,Finset.card_powerset]

theorem undoThinning_fairSubsets (f : Finset X → ℝ) (C : Finset X) :
    undoThinning (fairSubsets f) C = f C := by
  simp only [undoThinning,fairSubsets,mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ _ ≠ 0)]
  induction C using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a C ha ih =>
    rw [Finset.sum_powerset_insert ha,← Finset.sum_add_distrib]
    refine Eq.trans ?_ (ih (fun T => f (insert a T)))
    refine Finset.sum_congr rfl fun F hF => ?_
    have hf : a ∉ F := fun h => ha (Finset.mem_powerset.mp hF h)
    have hd : a ∉ C \ F := fun h => ha (Finset.mem_sdiff.mp h).1
    rw [Finset.sum_powerset_insert hf,Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem ha,Finset.insert_sdiff_of_notMem C hf,
      Finset.card_insert_of_notMem hd,pow_succ]
    ring

theorem undoThinning_inclusion (F : Finset X) (f : Finset X → ℝ) (C : Finset X) :
    undoThinning (fun T => if F ⊆ T then f (T \ F) else 0) C =
      if F ⊆ C then 2 ^ F.card * undoThinning f (C \ F) else 0 := by
  unfold undoThinning
  simp only [mul_ite,mul_zero,← Finset.sum_filter]
  split
  next hF =>
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun T _ => T \ F) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter,Finset.mem_powerset] at hT ⊢
      exact Finset.sdiff_subset_sdiff hT.1 (by rfl)
    · intro T hT U hU he
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hT).2, he,
        Finset.sdiff_union_of_subset (Finset.mem_filter.mp hU).2]
    · intro T hT
      have ht := Finset.mem_powerset.mp hT
      refine ⟨T ∪ F,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (ht.trans Finset.sdiff_subset) hF),Finset.subset_union_right⟩,?_⟩
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,(Finset.mem_sdiff.mp (ht h)).2⟩⟩
    · intro T hT
      have h := (Finset.mem_filter.mp hT).2
      have ht : (C \ F) \ (T \ F) = C \ T := by
        ext x
        simp only [Finset.mem_sdiff]
        exact ⟨fun h' => ⟨h'.1.1,fun hx => h'.2 ⟨hx,h'.1.2⟩⟩,
          fun h' => ⟨⟨h'.1,fun hx => h'.2 (h hx)⟩,fun h'' => h'.2 h''.1⟩⟩
      rw [ht,← Finset.card_sdiff_add_card_eq_card h,pow_add]
      ring
  next hF =>
    refine Finset.sum_eq_zero fun T ht => ?_
    exact (hF ((Finset.mem_filter.mp ht).2.trans
      (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1))).elim

end TFIMCKG
