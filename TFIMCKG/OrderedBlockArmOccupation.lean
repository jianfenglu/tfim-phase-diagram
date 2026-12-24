module
public import TFIMCKG.OrderedTwoBlockColor

/-! Deterministic part of §3.6 once the dyadic tail and local
uniqueness hold: convert actual short- and long-arm counts into
the dominant and competitor cluster weights used by Edwards–Sokal. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X C : Type*} [Fintype C]

theorem orderedArmCard_long_ge_short_sub_deficit (S : Finset X)
    (Short Long : X → Prop) (hSub : ∀ x∈S, Long x→Short x) :
    ((S.filter Short).card:ℝ) =
      ((S.filter Long).card:ℝ)+((S.filter (fun x => Short x ∧ ¬Long x)).card:ℝ) := by
  let A := S.filter Long
  let B := S.filter (fun x => Short x ∧ ¬Long x)
  have hEq : A∪B = S.filter Short := by
    ext x
    simp only [Finset.mem_union,Finset.mem_filter,A,B]
    constructor
    · rintro (⟨hx,hL⟩|⟨hx,hS,_⟩)
      · exact ⟨hx,hSub x hx hL⟩
      · exact ⟨hx,hS⟩
    · rintro ⟨hx,hS⟩
      by_cases h : Long x
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,hS,h⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hA hB
    have h := (Finset.mem_filter.mp hB).2.2
    exact h (Finset.mem_filter.mp hA).2
  exact_mod_cast (show (S.filter Short).card = A.card+B.card from by
    rw [← hEq,Finset.card_union_of_disjoint hd])

theorem orderedArmCluster_good_occupancy
    (S : Finset X) (Short Long : X → Prop) (hSub : ∀ x∈S,Long x→Short x)
    (q : X → C) (W : C) (small : C → Prop) (hW : ¬small W)
    (hLong : ∀ x∈S,Long x→q x=W)
    (hLarge : ∀ x∈S, ¬small (q x)→Short x)
    (M : ℝ) (hM : 0≤M)
    (hShort : M/2≤((S.filter Short).card:ℝ))
    (hLoss : ((S.filter (fun x => Short x ∧ ¬Long x)).card:ℝ)≤M/8) :
    3*M/8≤orderedBlockClusterOccupancy S q W ∧
      (∑ c,orderedCompetitorFiberWeight S q W small c)≤M/8 := by
  have hSize : 3*M/8≤((S.filter Long).card:ℝ) := by
    linarith only [orderedArmCard_long_ge_short_sub_deficit S Short Long hSub,hShort,hLoss]
  have hDom : ((S.filter Long).card:ℝ)≤orderedBlockClusterOccupancy S q W := by
    unfold orderedBlockClusterOccupancy
    exact_mod_cast (Finset.card_le_card (s:=S.filter Long) (t:=S.filter (fun x => q x=W)) (by
      intro x hx
      obtain ⟨hS,hL⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hS,hLong x hS hL⟩))
  refine ⟨hSize.trans hDom,?_⟩
  have hComp : (∑ c,orderedCompetitorFiberWeight S q W small c) =
      ((S.filter (fun x => q x≠W ∧ ¬small (q x))).card:ℝ) := by
    have h :=
      orderedBlockCluster_sum S q (fun c => if c≠W ∧ ¬small c then (1:ℝ) else 0)
    have hTerm (c : C) : orderedCompetitorFiberWeight S q W small c =
        orderedBlockClusterOccupancy S q c*(if c≠W ∧ ¬small c then (1:ℝ) else 0) := by
      unfold orderedCompetitorFiberWeight
      split <;> simp
    simp_rw [hTerm,h]
    rw [← Finset.sum_filter]
    simp
  rw [hComp]
  apply le_trans _ hLoss
  exact_mod_cast (Finset.card_le_card (s:=S.filter (fun x => q x≠W ∧ ¬small (q x)))
    (t:=S.filter (fun x => Short x ∧ ¬Long x)) (by
      intro x hx
      obtain ⟨hS,hNe,hSm⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hS,hLarge x hS hSm,fun hL => hNe (hLong x hS hL)⟩))

end TFIMCKG
